"""Check both prefix memberships at every later prime-power shift of the listed lower pairs."""

import argparse
from functools import lru_cache
import json
from math import isqrt
from pathlib import Path

from aggregate234_manifest import prime_sum
from check_listed_prime_power_partners import is_prime
from check_unbounded_prime_power_partners import candidates, triangle


def scan(source, executable):
    exe = executable.resolve(strict=True)

    @lru_cache(maxsize=None)
    def weighted(n, method):
        if n <= 1:
            return 0
        return prime_sum(exe, n, method)

    def sums(n, upper, independent=False):
        s = weighted(n, "--deleglise_rivat")
        if independent:
            assert s == weighted(n, "--lmo")
        return s if upper else triangle(n)-s

    def crossing(y, upper):
        lo, hi = 0, max(4, isqrt(2*y))
        while sums(hi, upper) < y:
            lo, hi = hi, 2*hi
        while hi-lo > 1:
            mid = (hi+lo)//2
            if sums(mid, upper) >= y:
                hi = mid
            else:
                lo = mid
        before, after = sums(hi-1, upper, True), sums(hi, upper, True)
        assert before < y <= after and after-before == hi and is_prime(hi) == upper
        return {"cutoff":hi,"below":y-before,"above":after-y}

    cases = []
    for row in json.loads(source.read_bytes())["all_triangular_nonprime_pairs"]:
        a = row["Index"]
        for b in candidates(a):
            y = triangle(b)
            cases.append({"a":a,"b":b,"value":y,"upper":crossing(y,True),"lower":crossing(y,False)})
    hits = [r for r in cases if r["upper"]["above"] == r["lower"]["above"] == 0]
    assert [(r["a"], r["value"]) for r in hits] == [(1,28)]
    return {"cases":cases,"triple_hits":hits}


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    for key in ("source","primesum","out"):
        cli.add_argument(key,type=Path)
    args = cli.parse_args()
    data = scan(args.source,args.primesum)
    args.out.write_text(json.dumps(data,indent=2)+"\n",encoding="utf8")
    print(len(data["cases"]), [r["value"] for r in data["triple_hits"]])
