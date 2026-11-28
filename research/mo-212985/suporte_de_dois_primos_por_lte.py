"""Exclude joint support {2,ell} for P(b) and C(p) by LTE and relative sizes."""
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations
import json
from math import gcd, isqrt


def prime_list(limit):
    flags = bytearray([1])*(limit+1)
    flags[:2] = bytes(2)
    for p in range(2,isqrt(limit)+1):
        if flags[p]:
            flags[p*p::p] = bytes(1+(limit-p*p)//p)
    return [p for p in range(3,limit+1,2) if flags[p]]


def classify(ell):
    # LTE bounds the smaller 2-part by B times the exponent and the
    # smaller ell-part by L times the exponent, also at Wieferich primes.
    b2 = (ell**2-1) & -(ell**2-1)
    power = ell
    while pow(2,ell-1,power*ell) == 1:
        power *= ell
    # R=J/h>116. In the pure case J < 1.5*max(B,L)*log2(R).
    # In the mixed case h=1 and J < 2.25*B*L*(log2(R))².
    # R/log2(R)² increases for R>e². Both imply R,J<2^m
    # once 2^m > (9/4)*B*L*m². In each case E < J*sqrt(R).
    m = 7
    while 4*(1<<m) <= 9*b2*power*m*m:
        m += 1
    upper = 1 << ((3*m+1)//2)
    odds = [1]
    while odds[-1]*ell < upper:
        odds.append(odds[-1]*ell)
    powers2 = [1<<i for i in range(1,upper.bit_length()-1)]
    evens = {q*n for q in powers2 for n in odds if q*n < upper}
    pure = sorted(odds+powers2)
    odds_set = set(odds)
    # If h>1, the two odd terms are nontrivial ell-powers. Modulo ell
    # and primitivity then force both even terms to be pure 2-powers.
    initial = [(1,j) for j in evens if 116<j<1<<m]
    initial.extend((h,j) for h,j in combinations(pure,2)
                   if h>1 and j>116*h and j<1<<m and (j-h)%2)
    flags = Counter()
    kept = []
    for h,j in initial:
        gap = j-h
        a = gap*gap
        denominator = 4*h*j
        if a<=29*denominator:
            continue
        for odd in odds:
            if odd<=j:
                continue
            for even in (odd-gap,odd+gap):
                if even<=j or even not in evens or (h>1 and even&(even-1)):
                    continue
                d,e = sorted((odd,even))
                if gcd(h,j,d,e)>1 or e*e*h>=j**3:
                    continue
                assert h+e == j+d and ((h in odds_set) != (j in odds_set))
                flags["ordered_shapes_after_geometry"] += 1
                if (a-1)**2 >= 16*h*j*d*e:
                    continue
                flags["after_lower_bound_on_r"] += 1
                # s <= a/den and r >= 4de/a. The estimate r-s < .52 log s
                # is from section 26. log s < .7*bit_length(floor(s_max)).
                log2_upper = (a//denominator).bit_length()
                if 250*(denominator*4*d*e-a*a) >= 91*log2_upper*denominator*a:
                    continue
                kept.append((ell,h,j,d,e))
    return power, m, flags, kept


def check(limit):
    totals = Counter()
    survivors, exceptional = [], []
    max_m = 0
    for ell in prime_list(limit):
        power,m,counts,kept = classify(ell)
        totals["odd_primes"] += 1
        totals.update(counts)
        survivors.extend(kept)
        max_m = max(m,max_m)
        if power>ell:
            exceptional.append((ell,power))
    return dict(cutoff=limit,counts=dict(totals),max_m=max_m,
                wieferich=exceptional,survivors=survivors)


if __name__=="__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--limit",type=int,default=10000)
    args = parser.parse_args()
    if not 3<=args.limit<=10**7:
        parser.error("limit must lie between 3 and 10^7")
    print(json.dumps(check(args.limit),indent=2))
