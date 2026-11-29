"""Enumerate genuine prime jumps that agree with two equally ranked lower blocks."""

from bisect import bisect_left
from itertools import accumulate
from math import isqrt
from pathlib import Path
import argparse
import json


def tri(t):
    return t*(t+1)//2


def check(cap):
    top = 4*cap+32
    flags = bytearray(b"\x01")*(top+1)
    flags[:2] = bytes(2)
    for n in range(2, isqrt(top)+1):
        if flags[n]:
            flags[n*n::n] = bytes((top-n*n)//n+1)
    primes = [n for n in range(2, top+1) if flags[n]]
    prime_sums = list(accumulate(primes))
    nonprimes = [n for n in range(1, top+1) if not flags[n]]
    lower = list(accumulate(nonprimes))
    index = {s: i for i, s in enumerate(lower)}
    found = []
    for i in range(1, len(primes)-1):
        p, q = primes[i:i+2]
        if p > 2*cap:
            break
        m = isqrt(q-p)
        if m*m != q-p:
            continue
        t, rem = divmod(p-tri(m), m)
        if t < 0 or rem or tri(t+2*m)-tri(t+m) != q:
            continue
        for ib, b in enumerate(nonprimes):
            if b > cap:
                break
            if b < 4:
                continue
            c = lower[ib]
            assert c+q <= lower[-1]
            left, right = index.get(c-p), index.get(c+q)
            if left is None or right is None or ib-left != right-ib:
                continue
            y = prime_sums[i]
            assert b == t+2 and m == 2 and ib-left == 2
            assert nonprimes[left+1:right+1] == list(range(b-1, b+3))
            p_small = prime_sums[bisect_left(primes, b)-1]
            assert tri(t+m)-c == p_small > 0
            assert [prime_sums[i+j]-tri(t+(j+1)*m) for j in (-1, 0, 1)] == [y-tri(b)]*3
            assert [prime_sums[i+j]-lower[ib+2*j] for j in (-1, 0, 1)] == [y-c]*3
            found.append({"B":b,"p":p,"q":q,"triangular_indices":[t,t+m,t+2*m],
                          "nonprime_cutoffs":[nonprimes[left],b,nonprimes[right]],
                          "prime_prefixes":prime_sums[i-1:i+2],
                          "triangular_minus_nonprime":p_small,
                          "upper_minus_triangular":y-tri(b),"upper_minus_nonprime":y-c})
    predicted = [b for b in range(4,cap+1) if flags[2*b-1] and flags[2*b+3] and not flags[2*b+1]
                 and all(not flags[x] for x in range(b-1,b+3))]
    assert sorted(r["B"] for r in found) == predicted
    return found


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("output", type=Path)
    cli.add_argument("--cap", type=int, default=2500)
    args = cli.parse_args()
    if args.cap < 55:
        cli.error("use a cutoff of at least 55 to include the worked example")
    rows = check(args.cap)
    report = {"cap":args.cap,"count":len(rows),"examples":rows}
    args.output.write_text(json.dumps(report, indent=2)+"\n", encoding="utf8")
    print(len(rows), next(r for r in rows if r["B"] == 55))
