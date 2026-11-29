"""Verify the two upper prime-sum brackets with a quotient-table sieve."""

import argparse
import json
from math import isqrt
from pathlib import Path
from time import perf_counter


CUTOFFS = (173_297_087, 245_648_639)


def prime_count_and_sum(n):
    if n <= 1:
        return dict(n=n, prime_count=0, prime_sum=0, states=0, prime_levels=0, updates=0)

    root = isqrt(n)
    keys = sorted(set(range(1, root + 1)) | {n // d for d in range(1, root + 1)}, reverse=True)
    sums = {v: v * (v + 1) // 2 - 1 for v in keys}
    counts = {v: v - 1 for v in keys}
    prime_levels = 0
    updates = 0
    for p in range(2, root + 1):
        first_difference = counts[p] - counts[p - 1]
        assert first_difference in (0, 1)
        assert sums[p] - sums[p - 1] == p * first_difference
        if not first_difference:
            continue
        prime_levels += 1
        base_sum, base_count = sums[p - 1], counts[p - 1]
        square = p * p
        for v in keys:
            if v < square:
                break
            at = v // p
            sums[v] -= p * (sums[at] - base_sum)
            counts[v] -= counts[at] - base_count
            updates += 1

    return dict(n=n, prime_count=counts[n], prime_sum=sums[n], states=len(keys),
                prime_levels=prime_levels, updates=updates)


def prime_by_trial(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))


def check_small():
    direct_sum, direct_count = 0, 0
    for n in range(257):
        if prime_by_trial(n):
            direct_sum += n
            direct_count += 1
        row = prime_count_and_sum(n)
        assert (row["prime_count"], row["prime_sum"]) == (direct_count, direct_sum), n


def main():
    local = Path(__file__).resolve().parent
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--coverage", type=Path, default=local / "cobertura_36t.json")
    cli.add_argument("--output", type=Path, default=local / "legendre235_check.json")
    args = cli.parse_args()
    coverage = json.loads(args.coverage.read_text(encoding="utf-8"))
    expected = {row["UpperPrime"]: row for row in coverage["all_triangular_nonprime_pairs"]}
    check_small()

    brackets = []
    start = perf_counter()
    for p in CUTOFFS:
        prev = prime_count_and_sum(p - 1)
        curr = prime_count_and_sum(p)
        ref = expected[p]
        Y = int(ref["Sum"])
        B, t = ref["Endpoint"], ref["Index"]
        lower = prime_count_and_sum(B)
        assert prime_by_trial(p)
        assert not prime_by_trial(B)
        assert t * (t + 1) // 2 == Y == B * (B + 1) // 2 - lower["prime_sum"]
        assert curr["prime_count"] - prev["prime_count"] == 1
        assert curr["prime_sum"] - prev["prime_sum"] == p
        assert Y - prev["prime_sum"] == ref["Below"] > 0
        assert curr["prime_sum"] - Y == ref["Above"] > 0
        brackets.append(dict(p=p, triangular_index=t, lower_nonprime_cut=B, lower_target=Y,
                             below=ref["Below"], above=ref["Above"], lower=lower,
                             previous=prev, current=curr))

    result = dict(complete=True, small_check_through=256, method="decreasing_floor_quotients",
                  coverage_file=args.coverage.name, brackets=brackets)
    args.output.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    for record in brackets:
        print(record["current"], "preceding sum", record["previous"]["prime_sum"])
    print(f"Elapsed {perf_counter() - start:.2f} s")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable arithmetic checks.")
    main()
