"""Enumerate possible primitive triples of centered indices at bounded upper mass."""

import argparse
import json
from fractions import Fraction as F
from math import factorial, gcd, isqrt, log
from pathlib import Path

from check_scales import GRID, boundary, error, logarithm, polynomial


def approximate(w):
    return sum(factorial(k)/2**k/w**(k+1) for k in range(12))


def lower_log(d, h):
    target = 1 - F(d*d, (d+2*h)**2)
    middle = 1/float(target) + .5
    for _ in range(4):
        middle += (approximate(middle)-float(target))*middle**2
    base = max(F(31), 1/target + F(49,100))
    ep = error(base, 1/target + F(521,1000))
    width = 3*float(ep)*(middle+1)**2 + 1e-8
    # Floating point only proposes endpoints. The exact tests certify them.
    while True:
        low = F(int((middle-width)*GRID)-1,GRID)
        high = F(int((middle+width)*GRID)+1,GRID)
        if polynomial(low)-ep > target and polynomial(high)+ep < target:
            return low, high
        width *= 2


def endpoint_log(target):
    lo, hi = 1/target + F(49,100), 1/target + F(521,1000)
    ep = error(max(F(31),lo),hi)
    left = boundary(lo-1,hi+1,lambda w: polynomial(w)-ep < target)[0]
    right = boundary(lo-1,hi+1,lambda w: polynomial(w)+ep < target)[1]
    return left,right


def candidates(limit):
    assert limit <= 10**9
    rows = []
    counts = dict(screened=0, lower_scale_too_large=0, upper_scale_too_large=0)
    min_w = logarithm(F(47175000000000))[0]
    min_l = logarithm(F(265393791432226))[0]
    pairs = examined = 0
    for d in range(1, isqrt(8*limit//31)+1, 2):
        last = isqrt(8*limit+d*d)
        for h in range(1,(d-1)//116+1):
            c = d+2*h
            if F(c*c, c*c-d*d) + F(521,1000) < min_w:
                continue
            pairs += 1
            wl, wh = lower_log(d,h)
            ep = error(max(F(31), wl+1))
            assert wh + 20 < 10000 and ep < F(1,20000)
            wm = float((wl+wh)/2)
            mid = d*wm**.5
            for _ in range(5):
                mid = d / approximate(wm + log(mid/c))**.5
            left = min(last, max(5*d, int(mid))) | 1
            right = left + 2

            def compare(s):
                lg_lo, lg_hi = logarithm(F(s,c))
                # 0 < log p - log B - log(s/c) < 1/B.
                low, high = wl+lg_lo, wh+lg_hi+F(1,10**13)
                target = F(d*d,s*s)
                if polynomial(low)+ep < target:
                    return -1
                if polynomial(high)-ep > target:
                    return 1
                return 0

            while left >= 5*d and compare(left) != -1:
                left -= 2
            while right <= last and compare(right) != 1:
                right += 2
            for s in range(max(5*d+2,left+2),min(last+1,right),2):
                if gcd(gcd(d,h),s) > 1:
                    continue
                if F(s*s,d*d) + F(521,1000) < min_l:
                    continue
                examined += 1
                if compare(s) == 0:
                    counts["screened"] += 1
                    pl, ph = endpoint_log(F(d*d,s*s))
                    bl, bh = endpoint_log(1-F(d*d,c*c))
                    gl, gh = logarithm(F(s,c))
                    if ph < bl + gl:
                        counts["lower_scale_too_large"] += 1
                        continue
                    if pl > bh + gh + F(1,10**13):
                        counts["upper_scale_too_large"] += 1
                        continue
                    rows.append(dict(d=d,h=h,s=s,mass=(s*s-d*d)//8))
    return dict(limit=limit, pairs=pairs, examined=examined,
                separate_intervals=counts, survivors=rows)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=10**7)
    destination = parser.add_mutually_exclusive_group()
    destination.add_argument("--save", type=Path)
    destination.add_argument("--check", type=Path)
    args = parser.parse_args()
    report = candidates(args.limit)
    if args.save:
        args.save.write_text(json.dumps(report, indent=1)+"\n",encoding="utf8")
    if args.check:
        assert report == json.loads(args.check.read_bytes())
    print(report)
