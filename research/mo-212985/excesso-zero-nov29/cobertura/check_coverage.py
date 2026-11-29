"""Join the two scans and independent endpoint controls through the final cutoff."""

import argparse
import json
from concurrent.futures import ThreadPoolExecutor
from math import isqrt
from pathlib import Path

from check_near import lower_extension, make_oracle, read, triangular
from scan_trillion import CHUNK, END, START


def anchor(cut, ps, pc):
    prime_mass = ps(cut)
    return dict(cut=cut, prime_count=pc(cut), prime_sum=str(prime_mass),
                nonprime_sum=str(triangular(cut) - prime_mass))


def inventory(folder, previous, ps, pc):
    near, near_pairs = lower_extension(folder, previous, ps, pc)
    old = read(previous)
    assert (near["start"], near["end"]) == (old["continuous_lower_cut"], START)
    # Both lower scans found precisely the same list. Only an exact lower
    # coincidence needs its prime-prefix bracket for the uniqueness check.
    assert all(row["tri_minus_nonprime"] != 0 for row in near_pairs)
    cuts = [*range(START, END, CHUNK), END]
    controls = read(folder / "anchors.json")
    assert [item["cut"] for item in controls] == cuts
    assert controls[0]["nonprime_sum"] == near["nonprime_prefix_at_end"]
    by_blocks = read(folder / "blocks-complete.json")
    by_gaps = read(folder / "gaps-complete.json")
    assert len(by_blocks) == len(by_gaps) == len(cuts) - 1
    candidates = []
    pieces = []
    for k, (block, gap) in enumerate(zip(by_blocks, by_gaps)):
        lo, hi = cuts[k:k+2]
        c0, c1 = controls[k:k+2]
        count = c1["prime_count"] - c0["prime_count"]
        for record in (block, gap):
            assert (record["start_exclusive"], record["end_inclusive"]) == (lo, hi)
            assert record["primes_in_interval"] == count
            assert record["nonprime_sum_at_end"] == c1["nonprime_sum"]
        assert block["width"] == 2048 and gap["radius"] == 0
        expected = sorted((x["Endpoint"], x["Index"], int(x["Sum"])) for x in block["hits"])
        actual = sorted((x["b"], x["t"], triangular(x["t"])) for x in gap["hits"])
        assert actual == expected and len(expected) == len(set(expected))
        for row in gap["hits"]:
            b, t, p = row["b"], row["t"], row["upper_prime"]
            value = triangular(t)
            assert lo < b <= hi and row["tri_minus_nonprime"] == 0
            assert ps(b - 1) == ps(b) and triangular(b) - ps(b) == value
            below, above = value - ps(p - 1), ps(p) - value
            assert below > 0 and above >= 0 and below + above == p
            assert (below, above) == (row["below"], row["above"])
            candidates.append(dict(b=b, t=t, value=str(value), p=p, below=below, above=above))
        pieces.append(dict(lo=lo, hi=hi, primes=count, nonprimes=hi-lo-count, pairs=len(actual)))

    final = controls[-1]
    cap = int(final["nonprime_sum"])
    assert cap > 10**27
    upper = read(folder / "upper.json")
    assert upper["cut"] == END and int(upper["bound"]) == cap
    p = upper["first_upper"]
    assert ps(p - 1) == int(upper["preceding_sum"]) <= cap < int(upper["first_sum_above"]) == ps(p)
    assert ps(p) - ps(p - 1) == p
    next_t = 1 + (isqrt(8 * cap + 1) - 1) // 2
    assert triangular(next_t - 1) <= cap < triangular(next_t)
    next_b = END + 1
    if ps(next_b) != ps(END):
        next_b += 1
    assert ps(next_b - 1) == ps(next_b) and triangular(next_b) - ps(next_b) > cap
    old_values = old["common_values"]
    extra_hits = [int(c["value"]) for c in candidates if c["above"] == 0]
    first_values = dict(triangular=str(triangular(next_t)),
                        nonprime_prefix=str(triangular(next_b) - ps(next_b)), prime_prefix=str(ps(p)))
    # A new common value must be at least each sequence's first term above cap.
    padded = max(map(int, first_values.values())) - 1
    return dict(previous_cut=near["start"], final_cut=END, nonprime_sum_at_end=str(cap),
                inclusive_value_bound=str(padded), first_sequence_values_above_final_cut=first_values,
                additional_nonprime_positions=(near["checked_nonprime_endpoints"] +
                                              sum(s["nonprimes"] for s in pieces)),
                prime_count_at_end=final["prime_count"], prime_sum_at_end=final["prime_sum"],
                common_values=sorted(old_values+extra_hits),
                triangular_nonprime_count=old["lower_pairs"]+len(candidates),
                new_triangular_nonprime_pairs=candidates, segments_after_near_search=pieces,
                necessary_indices_above_final_cut=dict(triangular_index=next_t, nonprime_cutoff=next_b,
                    nonprime_terms=END-final["prime_count"]+1, prime_cutoff=p, prime_terms=pc(p)))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", choices=["anchors", "verify"])
    for name in ("folder", "primecount", "primesum"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--previous", type=Path)
    args = parser.parse_args()
    ps = make_oracle(args.primesum.resolve(), ("--deleglise_rivat", "--lmo"))
    pc = make_oracle(args.primecount.resolve(), ("--gourdon", "--deleglise-rivat"))
    if args.stage == "anchors":
        cuts = [*range(START, END, CHUNK), END]
        with ThreadPoolExecutor(2) as workers:
            result = list(workers.map(lambda c: anchor(c, ps, pc), cuts))
        output = args.folder / "anchors.json"
    else:
        if not args.previous:
            parser.error("--previous is required for verify")
        result = inventory(args.folder, args.previous, ps, pc)
        output = args.folder / "coverage.json"
    output.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {output.name}")
