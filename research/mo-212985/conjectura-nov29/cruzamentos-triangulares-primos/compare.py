#!/usr/bin/env python3
"""Audit a completed upper scan and compare its genuine hits to lower sums."""

import argparse
from functools import lru_cache
import json
from math import log
from pathlib import Path

from verify import FRONTIER, HERE, WORK, ceiling, save, tool_value, triangle


def check_certificate(cert, prior):
    assert cert["complete"]
    bracket = prior["prime_prefix_bracket"]
    mass = int(bracket["preceding_sum"])
    rank = bracket["direct_prime_counts"]["--gourdon"][0]
    cursor = bracket["terminal_prime"] - 1
    assert (cert["interval"][0], cert["start_sum"], cert["start_rank"]) == (cursor, mass, rank)
    assert cert["certified_segments"][0]["filtered"]["first"] == cursor + 1
    assert mass + cursor == int(prior["inclusive_value_bound"])
    candidates = fallbacks = 0
    hits = []
    for row in cert["certified_segments"]:
        out = row["filtered"]
        left, right = row["interval"]
        assert (left, row["start_sum"], row["start_rank"]) == (cursor, mass, rank)
        assert left < out["first"] <= out["last"] <= right
        assert out["primes"] * out["first"] <= out["sum"] - mass <= out["primes"] * out["last"]
        assert 0 <= out["slack"] < out["t"]
        assert out["sum"] + out["slack"] == triangle(out["t"])
        # These stronger endpoint inequalities force the direct implementation
        # to take its five-or-six branch in every block of the segment.
        assert out["first"] > 5 * (out["t"] + 6 * 2048) + 10
        assert out["last"] <= 6 * ceiling(mass) + 21
        assert out["hit_count"] == len(out["hits"])
        for hit in out["hits"]:
            assert left < hit["prime"] <= right
            assert rank < hit["rank"] <= rank + out["primes"]
            assert mass < triangle(hit["t"]) <= out["sum"]
        rank += out["primes"]
        mass = out["sum"]
        cursor = right
        candidates += out["candidates"]
        fallbacks += out["fallbacks"]
        hits.extend(out["hits"])
    assert (cursor, cert["end_sum"], cert["end_rank"]) == (cert["interval"][1], mass, rank)
    assert cert["prime_prefixes"] == rank - cert["start_rank"]
    assert (cert["filtered_candidates"], cert["fallback_prefixes"], cert["hits"]) == (
        candidates, fallbacks, hits
    )
    return cert["certified_segments"][-1]["filtered"]


def lower_bracket(t, lower_sum):
    target = triangle(t)
    if t <= 1:
        return t
    # At t the prime contribution makes C(t)<T(t); the positive
    # nonprimes already include {1,4,6,...,2t} by 2t.
    lo, hi = t, 2 * t
    guess = t + int(t / (2 * log(2 * t)))
    for _ in range(16):
        estimate = lower_sum(guess)
        if estimate < target:
            lo = guess
        else:
            hi = guess
        if hi - lo == 1:
            return hi
        step = (target - estimate) // guess
        if step > 0:
            guess = min(hi - 1, guess + step)
        else:
            guess = max(lo + 1, guess + step)
        if not lo < guess < hi:
            guess = (lo + hi) // 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if lower_sum(mid) < target:
            lo = mid
        else:
            hi = mid
    return hi


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--certificate", type=Path, default=HERE / "upper-frontier.json")
    parser.add_argument("--primesum", type=Path, default=WORK / "primesum-1.8" / "primesum.exe")
    parser.add_argument("--primecount", type=Path, default=WORK / "primecount-9.1" / "primecount.exe")
    anchor_options = parser.add_mutually_exclusive_group()
    anchor_options.add_argument("--rank-cutoff", type=int)
    anchor_options.add_argument("--rank-anchor", type=Path)
    parser.add_argument("--rank-anchor-only", action="store_true")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()

    @lru_cache
    def lower_sum(b, mode="-d"):
        return triangle(b) - tool_value(args.primesum, b, mode)

    checked = {}
    if args.rank_cutoff is not None:
        b = args.rank_cutoff
        value = lower_sum(b)
        assert value == lower_sum(b, "-l")
        rank = tool_value(args.primecount, b, "--gourdon")
        assert rank == tool_value(args.primecount, b, "--deleglise-rivat")
        checked["lower_rank_anchor"] = dict(cutoff=b, sum=value, rank=b-rank)
    if args.rank_anchor is not None:
        recorded = json.loads(args.rank_anchor.read_text(encoding="utf-8"))
        checked["lower_rank_anchor"] = recorded["lower_rank_anchor"]

    if not args.rank_anchor_only:
        cert = json.loads(args.certificate.read_text(encoding="utf-8"))
        prior = json.loads(FRONTIER.read_text(encoding="utf-8-sig"))
        final = check_certificate(cert, prior)
        checked["last_prime"] = final["last"]
        checked["upper_sum"] = final["sum"]
        checked["upper_rank"] = cert["end_rank"]
        checked["lower_brackets"] = []
        for hit in cert["hits"]:
            target = triangle(hit["t"])
            p = hit["prime"]
            for mode in ("-d", "-l"):
                assert tool_value(args.primesum, p, mode) == target
                assert tool_value(args.primesum, p-1, mode) == target-p
            b = lower_bracket(hit["t"], lower_sum)
            below, above = lower_sum(b-1), lower_sum(b)
            assert (below, above) == (lower_sum(b-1, "-l"), lower_sum(b, "-l"))
            assert below < target <= above
            checked["lower_brackets"].append(dict(
                hit=hit, target=target, cutoff=b, below=below, above=above, equal=target == above,
            ))
        if not any(row["equal"] for row in checked["lower_brackets"]):
            checked["inclusive_value_bound"] = (
                triangle(final["t"]) - 1 if final["slack"] else final["sum"]
            )
            if "lower_rank_anchor" in checked:
                lower = checked["lower_rank_anchor"]
                assert lower["sum"] < final["sum"]
                checked["rank_ratio_bound"] = [lower["rank"], cert["end_rank"]]
    print(json.dumps(checked, indent=2))
    if args.output:
        save(args.output, checked)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("This auditor requires Python assertions.")
    main()
