"""Check chunk joins and arithmetic behind the two unrestricted ratio statements."""

import argparse
from fractions import Fraction
from itertools import pairwise
import json
from math import isqrt
from pathlib import Path


HERE = Path(__file__).resolve().parent


def read(path):
    return json.loads(path.read_text(encoding="utf-8"))


def reports(directory):
    summary = read(HERE / directory / "summary.json")
    parts = [read(HERE / directory / name) for name in summary["parts"]]
    assert parts[0]["first"] == summary["first"]
    assert parts[-1]["last"] == summary["last"]
    assert sum(part["upper_prefixes"] for part in parts) == summary["upper_prefixes"]
    assert [hit for part in parts for hit in part["matches"]] == summary["matches"]
    return parts


def verify_point(point):
    assert 1 <= point["i"] <= point["p"]
    assert 1 <= point["j"] <= point["b"]
    assert 0 < point["P"] <= point["i"] * point["p"]
    assert 0 < point["C"] <= point["j"] * point["b"]
    assert point["difference"] == point["P"] - point["C"]


def verify_run(parts):
    for part in parts:
        start, end = part["first"], part["last"]
        assert part["methods"] == ["merge", "gap"] and part["anchors_cross_checked"] is True
        assert part["input_first"] <= start["p"] <= end["p"] <= part["input_last"]
        assert start["difference"] >= 0
        assert -end["b"] < end["difference"] <= 0
        assert part["upper_prefixes"] == end["i"] - start["i"] + 1
        verify_point(start)
        verify_point(end)
        closest = part["closest"]
        assert start["i"] <= closest["i"] <= end["i"]
        assert start["j"] <= closest["j"] <= end["j"]
        assert closest["distance"] >= 0
        assert (closest["distance"] == 0) == bool(part["matches"])
        for hit in part["matches"]:
            verify_point(hit)
            assert start["i"] <= hit["i"] <= end["i"]
            assert start["j"] <= hit["j"] <= end["j"]
            assert start["P"] <= hit["P"] <= end["P"]
            assert hit["difference"] == 0
            centered = 8 * hit["P"] + 1
            root = hit["square_floor"]
            assert root**2 <= centered < (root + 1)**2
            assert hit["square_remainder"] == centered - root**2
    for left, right in pairwise(parts):
        assert left["input_last"] + 1 == right["input_first"]
        assert left["last"]["i"] + 1 == right["first"]["i"]
        assert left["last"]["P"] + right["first"]["p"] == right["first"]["P"]
    first, last = parts[0]["first"], parts[-1]["last"]
    return (first, last, sum(part["upper_prefixes"] for part in parts),
            [hit for part in parts for hit in part["matches"]])


def frontier(last):
    assert -last["b"] < last["difference"] < 0
    return Fraction(last["j"] - 1, last["i"])


def shared_prime(left, right):
    # Adjacent runs overlap at one prime rank. A lower anchor may differ
    # because the first point can be the preceding even cutoff.
    assert left["i"] == right["i"]
    assert left["p"] == right["p"]
    assert left["P"] == right["P"]


def check(record):
    low_first, low_last, low_count, low_hits = verify_run(record["low_chunks"])
    tail_first, tail_last, tail_count, tail_hits = verify_run(record["tail_chunks"])
    baseline = record["baseline"]
    previous_upper = baseline["final_prime_prefix"]
    previous_lower = baseline["final_nonprime_prefix"]
    assert (low_first["i"], low_first["p"], low_first["P"]) == (
        previous_upper["index"], previous_upper["end"], previous_upper["sum"])
    assert low_first["P"] - low_first["p"] < previous_lower["sum"] < low_first["P"]

    initial_hits = [row["y"] for row in baseline["hits"]] + [hit["P"] for hit in low_hits]
    known = record["oeis_positive_terms"]
    assert len(known) == 13 and known[0] > 0 and all(x < y for x, y in pairwise(known))
    assert initial_hits == known[:11]
    assert frontier(low_last) > 5
    assert all(0 < row["j"] <= 5 * row["i"] for row in baseline["hits"] + low_hits)
    assert [mass for mass in initial_hits if isqrt(8 * mass + 1)**2 == 8 * mass + 1] == [28]

    assert tail_first["P"] == tail_first["C"] == known[-1]
    assert [hit["P"] for hit in tail_hits] == [known[-1]]
    tail_start_ratio = Fraction(tail_first["j"], tail_first["i"])
    tail_end_ratio = frontier(tail_last)
    assert tail_start_ratio < Fraction(51, 10) < tail_end_ratio
    print(f"All 11 positive overlaps for j/i <= {frontier(low_last)} (> 5). "
          f"Tested {low_count} new prime prefixes through p={low_last['p']} and P={low_last['P']}.")
    print("Only 28 is triangular in that range.")
    print(f"Excluded half-open interval ({tail_start_ratio}, {tail_end_ratio}] containing 51/10. "
          f"{tail_count} tested prime prefixes through p={tail_last['p']} and P={tail_last['P']}.")
    bridge_first, bridge_last, bridge_count, bridge_hits = verify_run(record["bridge_chunks"])
    shared_prime(low_last, bridge_first)
    shared_prime(bridge_last, tail_first)
    assert bridge_last == tail_first
    assert bridge_hits[-1] == tail_hits[0]
    full_hits = baseline["hits"] + low_hits + bridge_hits + tail_hits[1:]
    masses = [hit["y"] if "y" in hit else hit["P"] for hit in full_hits]
    assert masses == known
    assert [mass for mass in masses if isqrt(8 * mass + 1)**2 == 8 * mass + 1] == [28]
    assert all(Fraction(hit["j"], hit["i"]) <= tail_end_ratio for hit in full_hits)
    total = low_count + bridge_count + tail_count - 2
    assert tail_last["i"] - low_first["i"] + 1 == total
    print(f"All 13 positive overlaps for j/i <= {tail_end_ratio} (> 51/10). "
          f"{total} new prime prefixes after the baseline, counting the two shared ranks once.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--collect", action="store_true", help="Build the certificate from exact scan outputs")
    parser.add_argument("--file", type=Path, default=HERE / "certificate.json")
    args = parser.parse_args()
    if args.collect:
        known = [int(line.split()[1]) for line in (HERE / "a154587.txt").read_text().splitlines()
                 if line and not line.startswith("#")][1:]
        record = dict(baseline=read(HERE.parent / "encontros-3-para-1" / "results.json"),
                      oeis_positive_terms=known,
                      low_chunks=reports("core") + reports("to-five"),
                      tail_chunks=reports("after-catalog") + reports("to-51-over-10"))
        record["bridge_chunks"] = reports("bridge")
        check(record)
        args.file.write_text(json.dumps(record, indent=2) + "\n", encoding="utf-8")
    else:
        check(read(args.file))


if __name__ == "__main__":
    main()
