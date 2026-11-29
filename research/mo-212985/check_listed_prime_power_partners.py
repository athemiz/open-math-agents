"""Check all prime-power displacements from the listed lower and upper pairs."""

import argparse
from functools import lru_cache
import json
from math import isqrt
from pathlib import Path

from aggregate234_manifest import prime_sum
from check_unbounded_prime_power_partners import candidates, triangle


def is_prime(p):
    if p < 2 or p % 2 == 0:
        return p == 2
    return all(p % d for d in range(3, isqrt(p)+1, 2))


def run(upper_input, lower_input, coverage, executable):
    exe = executable.resolve(strict=True)

    @lru_cache(maxsize=None)
    def dr(n):
        return prime_sum(exe, n, "--deleglise_rivat")

    @lru_cache(maxsize=None)
    def both(n):
        s = dr(n)
        assert s == prime_sum(exe, n, "--lmo")
        return s

    def bracket(p, y):
        low, high = p, p+1
        while not is_prime(high):
            high += 1
        if dr(p)+high < y:
            high = 2*p
            while dr(high) < y:
                low, high = high, 2*high
            while high-low > 1:
                mid = (low+high)//2
                if dr(mid) >= y:
                    high = mid
                else:
                    low = mid
        before, after = both(high-1), both(high)
        assert is_prime(high) and before < y < after and after-before == high
        return {"first_prime_above":high,"below":y-before,"above":after-y}

    uppers = []
    for row in json.loads(upper_input.read_bytes())["known_anchors"]:
        a, p = row["triangular_index"], row["terminal_prime"]
        y = triangle(a)
        assert both(p) == y and both(p-1) == y-p and is_prime(p)
        partners = [{"b":b,"y":str(triangle(b)),**bracket(p,triangle(b))} for b in candidates(a)]
        uppers.append({"a":a,"p":p,"y":str(y),"possible_triangular_partners":partners})

    coverage_record = json.loads(coverage.read_bytes())
    bound = int(coverage_record["new_inclusive_bound"])
    lowers = []
    for row in json.loads(lower_input.read_bytes())["all_triangular_nonprime_pairs"]:
        a, b = row["Index"], row["Endpoint"]
        assert triangle(a) == int(row["Sum"]) == triangle(b)-both(b)
        partners = candidates(a)
        assert all(triangle(t) <= bound for t in partners)
        lowers.append({"a":a,"B":b,"y":str(triangle(a)),"possible_later_indices":partners})
    return {"upper":uppers,"lower":lowers,"previous_computational_bound":str(bound)}


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    for name in ("upper_input","lower_input","coverage","primesum","out"):
        cli.add_argument(name,type=Path)
    args = cli.parse_args()
    results = run(args.upper_input,args.lower_input,args.coverage,args.primesum)
    args.out.write_text(json.dumps(results,indent=2)+"\n",encoding="utf8")
    print(len(results["upper"]), len(results["lower"]))
