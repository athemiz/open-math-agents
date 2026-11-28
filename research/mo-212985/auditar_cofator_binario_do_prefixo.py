"""Independent integer-log audit for binary cofactors 2^a, a=2,...,20.

Axler's two bounds imply, for L=log(p) >= 20 and u=1/L,
D_- < 2P(p)/p^2 < D_+, with D_±=u+u^2/2+u^3/2+c_±u^4
and c_- = 3/10, c_+ = 53/40. If P(p)=T(t) and y is the
squared ratio of 2p+1 to 2t+1, then |1/y-2P(p)/p^2|<2/p<2u^6.
For B_+=1-u/2-u^2/4+u^3 and B_-=1-u/2-u^2/4-2u^3,
B_+*(D_-/u-2u^5)>1>B_-*(D_+/u+2u^5).
Thus y+1/2 < L < y+1/2+1/80+2/400. The correction from L
to log(p+1/2) is less than 1/(2p), so log(p+1/2)<y+259/500.
"""

from argparse import ArgumentParser
from bisect import bisect_left
from collections import Counter
from fractions import Fraction as Q
from functools import cache
import json
from math import isqrt
from pathlib import Path


SCALE = 10**24
MINIMUM_P = 905_238_547
GRID = 512


def sieve(stop):
    flags = bytearray(b'\1') * (stop+1)
    flags[:2] = bytes(2)
    for d in range(2, isqrt(stop)+1):
        if flags[d]:
            flags[d*d::d] = bytes((stop-d*d)//d+1)
    return [d for d, prime in enumerate(flags) if prime]


def ceil_div(a, b):
    return -((-a)//b)


@cache
def grid_log(k):
    assert GRID <= k <= 2*GRID
    z = Q(k-GRID, k+GRID)
    partial, term = Q(0), z
    for j in range(32):
        partial += 2*term/(2*j+1)
        term *= z*z
    upper = partial + 2*term/(65*(1-z*z))
    return (partial*SCALE).__floor__(), (upper*SCALE).__ceil__()


@cache
def log_int(x):
    """Directed 10^-24 enclosures, using only integer operations on x."""
    e = x.bit_length()-1
    mantissa_den = 1 << e
    k, remainder = divmod(x*GRID, mantissa_den)
    lo, hi = grid_log(k)
    l2, h2 = grid_log(2*GRID)
    lo, hi = lo+e*l2, hi+e*h2
    if not remainder:
        return lo, hi
    correction_den = k*mantissa_den
    num, den = remainder, correction_den
    # Even partial sum is a lower bound, odd partial sum an upper bound.
    for j in range(1, 9):
        term_lo, remainder_term = divmod(SCALE*num, j*den)
        term_hi = term_lo + bool(remainder_term)
        if j % 2:
            lo += term_lo
            hi += term_hi
        else:
            lo -= term_hi
            if j < 8:
                hi -= term_lo
        num *= remainder
        den *= correction_den
    return lo, hi


def share(log_p, quartic):
    u = 1/log_p
    return u+u*u/2+u**3/2+quartic*u**4


def run(max_a):
    trial = [p for p in sieve(100_000) if p != 2]
    last_q = 2**(max_a+1)
    value_limit = (5*last_q-1)//3
    powers = []
    for r in sieve(value_limit):
        if r % 4 != 3:
            continue
        v, d = r, 1
        while v <= value_limit:
            powers.append((v,r,d))
            v, d = v*r, d+1
    powers.sort()
    values = [item[0] for item in powers]
    counts, rows, remaining = Counter(), [], []
    l2, h2 = grid_log(2*GRID)
    for a in range(2, max_a+1):
        q = 2**(a+1)
        start = bisect_left(values,3*q//5+1)
        end = bisect_left(values,(5*q+2)//3)
        for v,r,d in powers[start:end]:
            assert 3*q < 5*v and 3*v < 5*q
            counts['shapes'] += 1
            A, B = (q+v)**2, (q-v)**2
            lr, hr = log_int(r)
            lc, hc = log_int(q+v)
            lc, hc = lc-h2, hc-l2
            first = max(0,ceil_div(SCALE*(2*A+B)-2*B*hc,2*B*hr))
            last = (SCALE*(500*A+259*B)-500*B*lc)//(500*B*lr)
            assert last <= first
            for i in range(first,last+1):
                if (i+d) % 2 == 0:
                    continue
                counts['exponents_in_tight_window'] += 1
                smallest_L = max(Q(20), Q(i*lr+lc,SCALE)-Q(1,2*MINIMUM_P))
                largest_L = Q(i*hr+hc,SCALE)
                if largest_L < smallest_L:
                    continue
                eps = min(Q(2,MINIMUM_P),2/smallest_L**6)
                target = Q(B,A)
                if not (share(largest_L,Q(3,10))-eps <= target <= share(smallest_L,Q(53,40))+eps):
                    continue
                counts['after_axler'] += 1
                row = dict(a=a, r=r, d=d, i=i, q=q, v=v)
                if i*r.bit_length()+(q+v).bit_length() <= 4096:
                    g = r**i
                    p = ((q+v)*g-1)//2
                    t = (abs(q-v)*g-1)//2
                    row.update(p=str(p),t=str(t))
                    if p < MINIMUM_P:
                        row['reject'] = 'below_cutoff'
                        rows.append(row)
                        continue
                divisor = next((f for f in trial if ((q+v)*pow(r,i,f)-1) % f == 0), None)
                if divisor:
                    row['divisor'] = divisor
                else:
                    remaining.append(row)
                rows.append(row)
    return dict(max_a=max_a, counts=dict(counts), audit_candidates=rows, remaining=remaining)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--max-a', type=int, choices=range(2,21), default=20)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    result = run(args.max_a)
    args.output.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(dict(counts=result['counts'],remaining=result['remaining'])))
