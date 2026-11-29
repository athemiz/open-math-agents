"""Independently check smooth indices between the 36-trillion and 47-trillion catalogs."""

import argparse
from math import isqrt
from pathlib import Path

from find_cutoffs import PrimeRange, locate
from smooth_indices import HERE, direct, load_table, read_json, tri


def check(args):
    small = read_json(args.catalog)
    end = read_json(args.frontier)
    indices = load_table(args.table)
    cutoffs = [n for n in indices
               if small["end_inclusive"] < n <= end["interval"][1]]
    targets = [n for n in indices
               if int(small["nonprime_sum_at_end"]) < tri(n) <= int(end["final_nonprime_sum"])]
    gen = PrimeRange(args.library)
    def mass(n):
        return direct(args.primesum, n, "--deleglise_rivat", args.threads)
    for b in cutoffs:
        c = tri(b)-mass(b)
        t = (isqrt(8*c+1)-1)//2
        assert tri(t) < c < tri(t+1)
    for t in targets:
        row = locate(t, gen, mass)
        b = row["b"]
        assert b % row["compositeness_witness"] == 0
        exact = direct(args.primesum, b, "--deleglise_rivat", args.threads, alpha=5)
        assert exact == int(row["prime_sum"])
        assert tri(b)-exact-b < tri(t) < tri(b)-exact
    print("Strict misses in the intervening range:",len(cutoffs),"cutoffs and",len(targets),"targets")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("This verifier requires assertions.")
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--table", type=Path, required=True)
    ap.add_argument("--catalog", type=Path, default=HERE.parents[1]/"cobertura_36t.json")
    ap.add_argument("--frontier", type=Path, default=HERE.parent/"fronte-47"/"certificate.json")
    ap.add_argument("--primesum", type=Path, required=True)
    ap.add_argument("--library", type=Path, required=True)
    ap.add_argument("--threads", type=int, default=3)
    check(ap.parse_args())
