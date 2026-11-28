"""Bound the prime-power cofactor of a second triple intersection.

Loop over the two lower primitive factors. Integer inequalities for the
two sum ratios enclose every possible upper factor before factorization.
"""

from argparse import ArgumentParser
from functools import cache
from fractions import Fraction
from math import gcd, isqrt
import json
from pathlib import Path

from cofator_binario_do_prefixo import integer_log_bounds, SCALE


def cube_root(n):
    lo, hi = 0, 1 << ((n.bit_length()+2)//3)
    while lo < hi:
        m = (lo+hi+1)//2
        if m**3 <= n:
            lo = m
        else:
            hi = m-1
    return lo


def factor_table(n):
    least = [0]*(n+1)
    for p in range(2, isqrt(n)+1):
        if least[p] == 0:
            for m in range(p*p, n+1, p):
                if least[m] == 0:
                    least[m] = p

    @cache
    def powers(x):
        result = []
        while x > 1:
            p = least[x] or x
            power = 1
            while x % p == 0:
                x //= p
                power *= p
            result.append((p, power))
        return result
    return powers


def largest_power(h, j, d, e, powers):
    combined = {}
    for value in (h, j, d, e):
        for p, power in powers(value):
            combined[p] = combined.get(p, 1)*power
    assert combined[2] % 4 == 0
    combined[2] //= 4
    return max(combined.values())


def quad_root(gap, product):
    return (isqrt(gap*gap+4*product)-gap)//2


def log_endpoint(zlo, zhi):
    """Use the explicit prime-share bounds with z=T(x)/P(x)."""
    half = Fraction(1, 2)
    lo, hi = zlo+half, zhi+Fraction(13,25)
    assert lo > 29
    return (lo + 1/(4*hi) - 1/lo**2,
            min(hi, zhi+half+1/(4*lo)+2/lo**2))


def sharpen(zlo,zhi,coarse,lower_b):
    """Invert the two monotone rational bounds for 2P(x)/x²."""
    lo, hi = coarse
    for _ in range(28):
        w = (lo+hi)/2
        u = 1/w
        small = u+u*u/2+u**3/2+3*u**4/10
        if (1+Fraction(1,lower_b))/small < zlo:
            lo = w
        else:
            hi = w
    lower = lo
    lo, hi = coarse
    for _ in range(28):
        w = (lo+hi)/2
        u = 1/w
        large = u+u*u/2+u**3/2+53*u**4/40
        if 1/large > zhi:
            hi = w
        else:
            lo = w
    return lower, hi


def scale_stage(h,j,d,e):
    lower_b = 33*10**12
    # 2b+1=g(h+J), so 1/g² lies between zero and eta.
    eta = Fraction((h+j)**2, (2*lower_b+1)**2)
    sq = (j-h)**2
    slo = (sq-eta)/(4*h*j)
    shi = Fraction(sq, 4*h*j)
    rlo = Fraction(4*d*e, sq)
    rhi = 4*d*e/(sq-eta)
    wb = log_endpoint(1+slo,1+shi)
    wp = log_endpoint(1+rlo,1+rhi)
    lower_p, upper_p = integer_log_bounds(d+e)
    lower_j, upper_j = integer_log_bounds(h+j)
    ratio_lo = Fraction(lower_p-upper_j, SCALE)
    ratio_hi = Fraction(upper_p-lower_j, SCALE) + Fraction(1, 2*lower_b)
    if wp[0]-wb[1] > ratio_hi or wp[1]-wb[0] < ratio_lo:
        return 0
    wb = sharpen(1+slo,1+shi,wb,lower_b)
    wp = sharpen(1+rlo,1+rhi,wp,lower_b)
    if wp[0]-wb[1] > ratio_hi or wp[1]-wb[0] < ratio_lo:
        return 1
    return 2


def classify(limit):
    powers = factor_table(6*limit)
    candidates, shapes, tested = [], 0, 0
    for h in range(1, isqrt(4*limit//116)+1):
        max_j = cube_root((32*limit)**2//h)
        for j in range(116*h+1, max_j+1):
            if (j-h) % 2 == 0:
                continue
            gap = j-h
            a = gap*gap
            h_j = h*j
            if a <= 116*h_j:
                continue
            # A=(J-h)^2-1/g^2 is in [a-1,a), and s=A/(4hJ).
            # Since s<2^n, .52*log(s)<(91/250)*n.
            n = (a//(4*h_j)).bit_length()
            lo = (a-1)**2//(16*h_j)+1
            hi = (250*a*a+364*n*h_j*a-1)//(4000*h_j)
            low = quad_root(gap, lo)
            low += low*(low+gap) < lo
            high = min(quad_root(gap, hi), 4*limit//h)
            for d in range(max(j+1, low), high+1):
                e = d+gap
                if 2*e >= 3*d or h*e*e >= j**3 or gcd(gcd(h,j),d) != 1:
                    continue
                tested += 1
                q = h_j*d*e//4
                power = largest_power(h,j,d,e,powers)
                if q//power <= limit:
                    candidates.append(dict(h=h,J=j,D=d,E=e,Q=q,
                                           largest_prime_power=power,cofactor=q//power))
            shapes += 1
    stages = [scale_stage(r["h"],r["J"],r["D"],r["E"]) for r in candidates]
    return dict(limit=limit,lower_pairs=shapes,primitive_quadruples_tested=tested,
                candidates=candidates,coarse_scale_candidates=[r for r,k in zip(candidates,stages) if k],
                possible_scales=[r for r,k in zip(candidates,stages) if k==2])


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("limit", type=int)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if args.limit < 1:
        parser.error("the limit must be positive")
    result = classify(args.limit)
    if args.output:
        args.output.write_text(json.dumps(result,indent=2)+"\n",encoding="utf8")
    print(json.dumps({key: value if key!="candidates" else [len(value), value[:8]]
                      for key,value in result.items()}))
