"""Independently recompute every candidate and its two enclosing prime sums."""

from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from functools import cache
import json
from pathlib import Path
from subprocess import check_output


def triangle(n):
    return n*(n+1)//2


def audit(report, executable, jobs):
    @cache
    def prime_sum(n):
        values = [int(check_output([str(executable.resolve()),str(n),method,"-t1"]))
                  for method in ("--lmo","--deleglise_rivat")]
        assert values[0] == values[1], (n, values)
        return values[0]

    def check(row):
        b, t, p = (row[key] for key in ("Endpoint","Index","UpperPrime"))
        y = int(row["Sum"])
        assert triangle(t) == y == triangle(b)-prime_sum(b)
        assert prime_sum(b-1) == prime_sum(b)
        before, after = prime_sum(p-1), prime_sum(p)
        assert after-before == p and before < y <= after
        assert (y-before, after-y) == (row["Below"], row["Above"])
        return y, after == y

    edge = prime_count = 0
    for part in report["continuous_segments"]:
        assert part["start_exclusive"] == edge < part["end_inclusive"]
        edge = part["end_inclusive"]
        prime_count += part["primes_in_interval"]
        assert part["prime_count_at_end"] == prime_count
    assert edge == report["end_inclusive"] and prime_count == report["prime_count_at_end"]
    rows = report["all_triangular_nonprime_pairs"]
    assert len({r["Endpoint"] for r in rows}) == len(rows)
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        verified = list(pool.map(check, rows))
    triples = [y for y, hit in verified if hit]
    assert triples == [int(r["Sum"]) for r in report["all_triple_hits"]]
    print(f"Checked {len(verified)} distinct pairs; common values {triples}", flush=True)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path)
    parser.add_argument("--primesum", type=Path, required=True)
    parser.add_argument("--jobs", type=int, default=2, choices=range(1,33))
    args = parser.parse_args()
    audit(json.loads(args.report.read_bytes()), args.primesum, args.jobs)
