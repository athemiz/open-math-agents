"""Bound the possible primitive rank directions from 28 on detached prime bands."""

import argparse
from fractions import Fraction as F
from functools import cache
import json
from math import ceil, floor, gcd, isqrt
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "cruzamentos-triangulares-primos"))
from compare import lower_bracket
from verify import WORK, tool_value, triangle


def input_data(start, widths, sums, counts):
    def two(exe, n, alg1, alg2):
        v = tool_value(exe, n, alg1)
        assert v == tool_value(exe, n, alg2)
        return v

    @cache
    def lower(b):
        return triangle(b) - tool_value(sums, b, "-d")

    mass = two(sums, start, "-d", "-l")
    t = (isqrt(8*mass+1)-1)//2
    b = lower_bracket(t, lower)
    while lower(b) < mass:
        b += 1
    c = triangle(b) - two(sums, b, "-d", "-l")
    previous = triangle(b-1) - two(sums, b-1, "-d", "-l")
    assert previous == c-b < mass <= c
    return dict(start=start, mass=mass, t_floor=t, B=b, C=c, C_previous=previous,
                lower_rank=b-two(counts, b, "--gourdon", "--deleglise-rivat"),
                prime_ranks={str(start+h):two(counts, start+h, "--gourdon", "--deleglise-rivat")
                             for h in [0]+widths})


def first_common_denominator(i_interval, t_interval, limit, feasible=None):
    ilo, ihi = i_interval
    tlo, thi = t_interval
    a,b,c,d = ilo.numerator,ilo.denominator,ihi.numerator,ihi.denominator
    e,f,g,s = tlo.numerator,tlo.denominator,thi.numerator,thi.denominator
    for n in range(1, limit+1):
        for k in range(-(-a*n//b), c*n//d+1):
            for w in range(-(-e*n//f), g*n//s+1):
                if gcd(gcd(k, w), n) != 1:
                    continue
                row = dict(n=n, k=k, w=w, j=w-n)
                if feasible is None:
                    return row
                multiplicities = feasible(n,k,w)
                if multiplicities:
                    row["possible_g"] = multiplicities
                    return row
    return None


def bounds(record, end, collect=None):
    start, b, mass = (record[k] for k in ("start", "B", "mass"))
    ranks = record["prime_ranks"]
    h_max = ranks[str(end)] - ranks[str(start)]
    assert h_max > 0 and record["C_previous"] == record["C"]-b < mass <= record["C"]
    scale = 10**12
    u0 = F(isqrt((8*mass+1)*scale**2),2*scale)
    margin = F(1,2*scale)
    assert u0**2 <= 2*mass+F(1,4) < (u0+margin)**2
    assert record["t_floor"] == floor(u0-F(1,2))
    upper_mass = mass + h_max * end
    u1 = F(isqrt(8*upper_mass+1)+1,2)  # Upper bound for x+1/2 throughout.
    b1 = b+2*(ceil(F(h_max*end,b))+2)
    # Every subsequent integer rank costs >= b in mass; lower endpoints
    # advance by at most two per rank once the initial partial cell ends.
    assert b > u1
    alpha = (F(start,u1), F(end,u0))
    beta = (start*(1/u1-F(1,b)), end*(1/u0-F(1,b1)))
    assert 0 < beta[0] < beta[1] and 0 < alpha[0] < alpha[1]
    u_rank = record["lower_rank"]+F(mass-record["C"],b)
    x0lo = u0-F(1,2)
    # Anchor 28 has prime rank 5, triangular index 7, nonprime rank 5.
    d0lo = x0lo-u_rank-2
    d0hi = d0lo+margin
    k0 = ranks[str(start)]-5
    w0 = x0lo-7
    assert d0lo > 0
    def enclosure(base_min, base_max, growth_min, growth_max):
        # A ratio of affine functions has its extremum at an endpoint.
        low = min((base_min+h*growth_min)/(d0hi+h*beta[1]) for h in [0,h_max])
        high = max((base_max+h*growth_max)/(d0lo+h*beta[0]) for h in [0,h_max])
        return low, high

    i_box = enclosure(k0, k0, 1, 1)
    t_box = enclosure(w0, w0+margin, alpha[0], alpha[1])
    constraints = [
        (w0,w0+margin,alpha),
        (u_rank-5,u_rank-5,(F(start,b1),F(end,b))),
        (d0lo,d0hi,beta),
    ]
    def feasible(n,k,w):
        # h=k*g-k0 is the same integer in all three rank inequalities.
        lo, hi = ceil(F(k0,k)), floor(F(k0+h_max,k))
        for v,(base_lo,base_hi,(sl,su)) in zip([w,w-n,n],constraints):
            for coeff,rhs in [(v-sl*k,base_lo-sl*k0),
                              (su*k-v,su*k0-base_hi)]:
                if coeff > 0:
                    lo = max(lo,ceil(rhs/coeff))
                elif coeff < 0:
                    hi = min(hi,floor(rhs/coeff))
                elif rhs > 0:
                    return None
        return [lo,hi] if lo <= hi else None

    if h_max <= 500_000:
        # Enumerate the integer ranks in the strips. Use exact rational
        # endpoints written with a common denominator to avoid rounding.
        from math import lcm
        lines = []
        for left,right,(sl,su) in constraints:
            for intercept,slope in [(left,sl),(right,su)]:
                den = lcm(intercept.denominator,slope.denominator)
                lines.append((int(den*intercept),int(den*slope),den))
        def endpoints(i,h):
            a,b,d = lines[2*i]
            c,e,f = lines[2*i+1]
            return (-(-(a+b*h)//d),(c+e*h)//f)
        best = None
        count = 0
        for h in range(h_max+1):
            wl,wh = endpoints(0,h)
            if wl > wh:
                continue
            jl,jh = endpoints(1,h)
            dl,dh = endpoints(2,h)
            for w_abs in range(wl,wh+1):
                for d_abs in range(max(dl,w_abs-jh),min(dh,w_abs-jl)+1):
                    count += 1
                    if collect is not None:
                        collect.append((h,7+w_abs,5+w_abs-d_abs))
                    divisor = gcd(gcd(w_abs,k0+h),d_abs)
                    candidate = (d_abs//divisor,(k0+h)//divisor,w_abs//divisor)
                    if best is None or candidate < best:
                        best = candidate
        direction = None
        if best:
            n,k,w = best
            mult = feasible(n,k,w)
            assert mult
            direction = dict(n=n,k=k,w=w,j=w-n,possible_g=mult)
        return dict(end=end,prime_ranks_added=h_max,integral_strip_points=count,
                    first_joint_direction=direction)

    limit = 200_000
    answer = first_common_denominator(i_box,t_box,limit)
    return dict(end=end, prime_ranks_added=h_max,
                k_over_n=[str(q) for q in i_box], w_over_n=[str(q) for q in t_box],
                searched_through_n=limit,first_box_direction=answer,
                first_joint_direction=first_common_denominator(i_box,t_box,limit,feasible))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--start", type=int, default=10**15)
    parser.add_argument("--widths", nargs="+", type=int, default=[10**5,10**6,10**7,10**9,10**10,10**11,10**12,10**13])
    parser.add_argument("--sums", type=Path, default=WORK / "primesum-1.8/primesum.exe")
    parser.add_argument("--counts", type=Path, default=WORK / "primecount-9.1/primecount.exe")
    parser.add_argument("--output", type=Path)
    parser.add_argument("--reuse", type=Path, help="reuse oracle inputs from an existing record")
    parser.add_argument("--check", type=Path)
    options = parser.parse_args()
    if options.check:
        saved = json.loads(options.check.read_text(encoding="utf8"))
        inputs = saved["inputs"]
        assert [bounds(inputs, row["end"]) for row in saved["bands"]] == saved["bands"]
        print("Verified all rational boxes and the least common denominators.")
    else:
        if options.reuse:
            previous = json.loads(options.reuse.read_text(encoding="utf8"))
            inputs = previous["inputs"]
            ends = [row["end"] for row in previous["bands"]]
        else:
            inputs = input_data(options.start, options.widths, options.sums, options.counts)
            ends = [options.start+h for h in options.widths]
        bands = [bounds(inputs, end) for end in ends]
        data = json.dumps(dict(inputs=inputs,bands=bands), indent=2)+"\n"
        if options.output:
            options.output.write_text(data,encoding="utf8")
        print(json.dumps([row["first_joint_direction"] for row in bands]))
