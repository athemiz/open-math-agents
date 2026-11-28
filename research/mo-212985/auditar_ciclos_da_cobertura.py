"""Check cycle indices and their separation at a covered boundary."""

from argparse import ArgumentParser
from itertools import pairwise
from math import isqrt
from pathlib import Path
from subprocess import check_output
import json


def audit(report_path, primecount_path):
    report = json.loads(report_path.read_bytes())
    executable = str(primecount_path.resolve())

    def count(n):
        lmo, dr = (int(check_output([executable, str(n), algorithm, "-t1"]))
                   for algorithm in ("--lmo", "--deleglise-rivat"))
        assert lmo == dr, (n, lmo, dr)
        return lmo

    cycles = []
    pairs = sorted(report["all_triangular_nonprime_pairs"], key=lambda row: row["Index"])
    for pair in pairs:
        b, t = pair["Endpoint"], pair["Index"]
        assert t * (t + 1) // 2 == int(pair["Sum"])
        cycles.append(t - b + count(b))
    assert len(cycles) == 21
    assert all(b - a >= 2 for a, b in pairwise(cycles))

    b = report["end_inclusive"]
    assert b == 36 * 10**12
    pi = count(b)
    assert pi == report["prime_count_at_end"]
    value = b * (b + 1) // 2 - int(report["prime_sum_at_end"])
    assert value == int(report["nonprime_sum_at_end"])
    t = (isqrt(1 + 8 * value) - 1) // 2
    assert t * (t + 1) // 2 < value < (t + 1) * (t + 2) // 2
    assert t + 1 == report["minimum_t"]
    assert 11743 * 25 < 68 * 4320
    assert 68**30 < (t + 1) * 25**30
    assert 68**31 < b * 25**31

    next_cycle_lower = t + 1 - b + pi
    return {"cycles": cycles, "next_cycle_lower": next_cycle_lower,
            "boundary_gap_lower": next_cycle_lower - cycles[-1]}


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path)
    parser.add_argument("primecount", type=Path)
    args = parser.parse_args()
    print(json.dumps(audit(args.report, args.primecount), indent=2))
