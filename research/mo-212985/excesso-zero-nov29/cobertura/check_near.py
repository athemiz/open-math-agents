"""Recompute both sides of every near pair and splice the uninterrupted searches."""

import argparse
import json
import subprocess
from concurrent.futures import ThreadPoolExecutor
from functools import cache
from pathlib import Path


def read(path):
    return json.loads(path.read_bytes())


def triangular(n):
    return n * (n + 1) // 2


def make_oracle(executable, methods):
    @cache
    def query(n):
        answers = [int(subprocess.check_output([str(executable), str(n), "-t1", mode]))
                   for mode in methods]
        if len(set(answers)) != 1:
            raise ArithmeticError(f"Two methods disagree at {n}")
        return answers[0]
    return query


def lower_extension(folder, previous, ps, pc):
    blocks = read(folder / "blocks.json")
    gaps = read(folder / "gaps.json")
    prior = read(previous)
    lo, hi, radius = 36_200_000_000_000, 36_400_000_000_000, 2048
    assert (blocks["start"], blocks["end"], blocks["radius"]) == (lo, hi, radius)
    assert (gaps["start_exclusive"], gaps["end_inclusive"], gaps["radius"]) == (lo, hi, radius)
    assert (prior["continuous_lower_cut"], prior["common_values"]) == (lo, [28])
    assert int(prior["new_inclusive_bound"]) == triangular(lo) - ps(lo)
    left = lo
    all_blocks = []
    for part in blocks["pieces"]:
        assert part["lo"] == left < part["hi"]
        left = part["hi"]
        assert pc(left) - pc(part["lo"]) == part["prime_count"]
        block_total = (left - part["lo"] + blocks["width"] - 1) // blocks["width"]
        assert part["inspected"] + part["rejected"] == block_total
        assert all(part["lo"] < b <= left for b, _, _ in part["rows"])
        all_blocks.extend(part["rows"])
    assert left == hi
    hit_rows = gaps["hits"]
    near_pairs = [[r["b"], r["t"], r["tri_minus_nonprime"]] for r in hit_rows]
    assert sorted(all_blocks) == sorted(near_pairs)
    assert len(near_pairs) == len(set(map(tuple, near_pairs)))
    assert all(abs(row[2]) <= radius for row in near_pairs)
    assert pc(hi) - pc(lo) == gaps["primes_in_interval"]
    bound = triangular(hi) - ps(hi)
    assert str(bound) == gaps["nonprime_sum_at_end"]
    return dict(start=lo, end=hi, radius=radius, nonprime_prefix_at_end=str(bound),
                checked_nonprime_endpoints=hi-lo-(pc(hi)-pc(lo))), hit_rows


def verify(folder, previous, ps, pc):
    summary, hit_rows = lower_extension(folder, previous, ps, pc)

    def inspect(row):
        b, t, p = row["b"], row["t"], row["upper_prime"]
        T = triangular(t)
        mass = ps(b)
        C = triangular(b) - mass
        assert ps(b - 1) == mass and T - C == row["tri_minus_nonprime"]
        assert abs(T - C) <= summary["radius"]
        lower, upper = ps(p - 1), ps(p)
        assert lower < T <= upper and upper - lower == p
        assert (T - lower, upper - T) == (row["below"], row["above"])
        spans = [max(T, C, v) - min(T, C, v) for v in (lower, upper)]
        return dict(b=b, t=t, p=p, signed_lower_difference=T-C,
                    lower_distance=abs(T-C), prime_distance=min(T-lower, upper-T),
                    min_span=min(spans))

    with ThreadPoolExecutor(3) as pool:
        audited = list(pool.map(inspect, hit_rows))
    # List precisely the thresholds at which the minimum upper distance falls.
    frontier = []
    best = None
    for threshold in sorted({r["lower_distance"] for r in audited}):
        group = [r for r in audited if r["lower_distance"] == threshold]
        cost = min(r["prime_distance"] for r in group)
        if best is None or cost < best:
            frontier.append(dict(threshold=threshold, prime_distance=cost,
                                 witnesses=[r for r in group if r["prime_distance"] == cost]))
            best = cost
    return dict(**summary, near_pairs=len(audited),
                triangle_hits=[r for r in audited if r["lower_distance"] == 0],
                common_hits=[r for r in audited if r["min_span"] == 0],
                closest_lower=min((r["lower_distance"] for r in audited), default=None),
                least_span_within_radius=min((r["min_span"] for r in audited), default=None),
                upper_distance_frontier=frontier)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run this verifier without -O.")
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("folder", "previous", "primecount", "primesum", "output"):
        parser.add_argument("--" + name, type=Path, required=True)
    args = parser.parse_args()
    ps = make_oracle(args.primesum.resolve(), ("--deleglise_rivat", "--lmo"))
    pc = make_oracle(args.primecount.resolve(), ("--gourdon", "--deleglise-rivat"))
    result = verify(args.folder, args.previous, ps, pc)
    args.output.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print({k: v for k, v in result.items() if k != "upper_distance_frontier"})
