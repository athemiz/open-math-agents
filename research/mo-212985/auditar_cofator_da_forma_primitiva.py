"""Enumerate the forms by positions that are units at a prime.

For a primitive solution of h+E=J+D, at least two entries are units
at every prime. Removing the exact prime power from Q leaves a product
of four unit parts, bounded by 4*M (or M for the prime 2). If two entries
are scaled, their minimum valuation is at most the valuation of the
signed sum of the two units. Once one scaled value is chosen, the other
is recovered from the exact linear equation. One scaled entry is forced
by the three units. This covers M <= 100000 without any scan on (h,J,D).

For a second coincidence let g be the gcd of b-t, b+t+1, p-t, p+t+1.
The normalized entries are (h,J,D,E); g is odd and g(D+E) = 3 mod 4.
Use b >= B_FLOOR (the finite verification covers smaller b), and put
A=(J-h)^2-1/g^2. Then s=A/(4hJ)>29 and r=4DE/A. The prime-share
estimates in sections 20, 24 and 26 of resultado-parcial.txt give
0 < r-s < (13/25)log(s) and the bounds applied in log_index and
inverse_bounds. In particular R=J/h > 116. Because r>s>29,
p(p+1)>30t(t+1) and p>5t+2, hence E<3D/2. The exact relation
DE=rA/4 and s<r<2s imply
    D/J > (1-2/R)*sqrt(R/24) > sqrt(R)/8,
    h*E^2 < 3*J^3/16 < J^3.
The first bound and D<=4*M/h imply J^3<=1024*M^2/h.

There are always at least two units at the chosen prime. If an upper
entry D or E is a unit, the product of the unit parts is >= hD. If D,E
both scale, h,J are units and their difference bounds the smaller
prime power removed from D,E by J-h. Thus the product of the unit
parts is > hJD/J=hD. In both cases D<=4*M/h.

The output is a compact certificate summary. Use --forms to retain the
full list and --reference to cross-check another enumeration's list.
All decisions are rational or integer. Decimal displays are not used.
"""

from argparse import ArgumentParser
from functools import cache
from fractions import Fraction as Q
from itertools import combinations
from math import gcd, isqrt
from pathlib import Path
import json


SIGN = (1, -1, -1, 1)
MINIMUM = (1, 117, 118, 234)
B_FLOOR = 33_000_000_000_000
GAP_SCALE = 10**12


def initials(limit):
    smallest = list(range(limit + 1))
    for p in range(2, isqrt(limit)+1):
        if smallest[p] == p:
            for n in range(p*p, limit+1, p):
                if smallest[n] == n:
                    smallest[n] = p
    return smallest


def factorization(n, smallest):
    factors = {}
    while n > 1:
        q = smallest[n]
        e = 0
        while n % q == 0:
            n //= q
            e += 1
        factors[q] = e
    return factors


def cube_root(n):
    a, b = 0, 1 << ((n.bit_length()+2)//3)
    while b-a > 1:
        m = (a+b)//2
        if m**3 <= n:
            a = m
        else:
            b = m
    return a


def clear(n, p):
    while n % p == 0:
        n //= p
    return n


def shapes(limit, smallest):
    cap = 4*limit
    highest = (isqrt(cap//116), cube_root(1024*limit**2), cap, 6*limit)
    assert cap < MINIMUM[0]*MINIMUM[1]*MINIMUM[2]*MINIMUM[3]
    seen = set()

    def add(q):
        h, j, d, e = q
        if not (0 < h < j < d < e and 116*h < j and 2*e < 3*d and d*h <= cap):
            return
        if not ((h+j)%2 and (d+e)%2 and gcd(h,j,d,e) == 1):
            return
        if not (h*e*e < j**3 <= 64*h*d*d):
            return
        assert h+e == j+d
        seen.add(q)

    for omitted in range(4):
        i,j,k = [x for x in range(4) if x != omitted]
        for u in range(MINIMUM[i], min(highest[i], cap//(MINIMUM[j]*MINIMUM[k]))+1):
            for v in range(max(MINIMUM[j],u+1), min(highest[j],cap//(u*MINIMUM[k]))+1):
                for w in range(max(MINIMUM[k],v+1), min(highest[k],cap//(u*v))+1):
                    x = -SIGN[omitted]*(SIGN[i]*u+SIGN[j]*v+SIGN[k]*w)
                    if MINIMUM[omitted] <= x <= highest[omitted]:
                        row = [u,v,w]
                        row.insert(omitted,x)
                        add(tuple(row))

    for i,j in combinations(range(4),2):
        x,y = [k for k in range(4) if k not in (i,j)]
        for u in range(MINIMUM[i], min(highest[i],cap//MINIMUM[j])+1):
            for v in range(max(MINIMUM[j],u+1), min(highest[j],cap//u)+1):
                uv = u*v
                target = -SIGN[i]*u-SIGN[j]*v
                if abs(target) <= 1:
                    continue
                for prime, val in factorization(abs(target),smallest).items():
                    if uv > (limit if prime == 2 else cap) or uv % prime == 0:
                        continue
                    available = (limit if prime == 2 else cap)//uv
                    for a,b in ((x,y),(y,x)):
                        power = 1
                        for _ in range(val):
                            power *= prime
                            alpha_min = (MINIMUM[a]+power-1)//power
                            alpha_max = min(available,highest[a]//power)
                            for alpha in range(alpha_min,alpha_max+1):
                                if alpha % prime == 0:
                                    continue
                                ar = alpha*power
                                br = (target-SIGN[a]*ar)*SIGN[b]
                                if not MINIMUM[b] <= br <= highest[b] or br%power:
                                    continue
                                if alpha*clear(br,prime) > available:
                                    continue
                                row = [0]*4
                                row[i],row[j],row[a],row[b] = u,v,ar,br
                                add(tuple(row))
    return seen


@cache
def log_bounds(x):
    """Directed rational bounds by atanh after reduction by powers of 2."""
    def normalized(v):
        z = (v-1)/(v+1)
        power = z
        z2 = z*z
        lo = Q(0)
        for k in range(32):
            lo += 2*power/(2*k+1)
            power *= z2
        return lo, lo+2*power/(65*(1-z2))
    shift = x.numerator.bit_length()-x.denominator.bit_length()
    assert shift >= 0
    mantissa = x/(1<<shift)
    if mantissa < 1:
        shift -= 1
        mantissa *= 2
    assert 1 <= mantissa < 2
    low, high = normalized(mantissa)
    log2lo, log2hi = normalized(Q(2))
    return low+shift*log2lo, high+shift*log2hi


def delta_test(h,j,d,e,gmin):
    """Whether some admissible g reaches s>29 and 0<delta<.52 log(s).

    Both s and delta are monotone in A=(J-h)^2-1/g^2, in opposite
    directions. If positivity persists at the limit, test the limiting
    upper inequality strictly. Otherwise test the largest g in the
    residue class 3*(D+E) mod 4 with positive delta. The search has an
    integer upper cutoff because (J-h)^4 and 16hJDE differ by >= 1.
    """
    target = 16*h*j*d*e
    K = (j-h)**2
    pos_min = (K*gmin*gmin-1)**2 < target*gmin**4
    if K <= 116*h*j:
        return 's_at_most_29', None
    if not pos_min:
        return 'delta_nonpositive', None
    if K*K <= target:
        A = Q(K)
        gmax = None
    else:
        upper = isqrt(2*K)//4+2
        below = 0
        while upper-below > 1:
            m = (upper+below)//2
            g = gmin+4*m
            if (K*g*g-1)**2 < target*g**4:
                below = m
            else:
                upper = m
        gmax = gmin+4*below
        A = K-Q(1,gmax*gmax)
    s = A/(4*h*j)
    delta = 4*d*e/A-s
    if s <= 29:
        return 's_at_most_29', gmax
    rough = delta < Q(91,250)*(s.numerator//s.denominator).bit_length()
    if not rough:
        return 'delta_above_rough_bound', gmax
    lo, hi = log_bounds(s)
    if delta < Q(13,25)*lo:
        return 'admissible', gmax
    if delta >= Q(13,25)*hi:
        return 'delta_above_exact_bound', gmax
    raise ArithmeticError('logarithm comparison needs refinement')


def log_index(lo,hi):
    coarse_lo,coarse_hi = lo+Q(1,2), hi+Q(13,25)
    return (max(coarse_lo,lo+Q(1,2)+1/(4*coarse_hi)-1/coarse_lo**2),
            min(coarse_hi,hi+Q(1,2)+1/(4*coarse_lo)+2/coarse_lo**2))


def inverse_bounds(zlo, zhi, bracket):
    """Refine log(x) using explicit lower and upper bounds for 2P(x)/x²."""
    def reciprocal(w, extra):
        u = 1 / w
        return u+u*u/2+u**3/2+extra*u**4

    lo, hi = bracket
    for _ in range(32):
        w = (lo+hi)/2
        if (1+Q(1,B_FLOOR))/reciprocal(w,Q(3,10)) < zlo:
            lo = w
        else:
            hi = w
    left = lo
    lo, hi = bracket
    for _ in range(32):
        w = (lo+hi)/2
        if 1/reciprocal(w,Q(53,40)) > zhi:
            hi = w
        else:
            lo = w
    return left, hi


def windows(h,j,d,e,gmin,gmax):
    K = (j-h)**2
    A_lo = K-Q(1,gmin*gmin)
    A_hi = Q(K) if gmax is None else K-Q(1,gmax*gmax)
    b_ratio = 1+A_lo/(4*h*j), 1+A_hi/(4*h*j)
    p_ratio = 1+4*d*e/A_hi, 1+4*d*e/A_lo
    b_log, p_log = log_index(*b_ratio), log_index(*p_ratio)
    ln_low,ln_high = log_bounds(Q(d+e,h+j))
    # p/b = ((D+E)/(h+J))*(1-1/(g(D+E)))/(1-1/(g(h+J))).
    ln_high += Q(1, 2*B_FLOOR)
    def distance(b_interval,p_interval):
        b_low,b_high = b_interval
        p_low,p_high = p_interval
        return max(p_low-b_high-ln_high,ln_low-(p_high-b_low))

    coarse = distance(b_log,p_log)
    if coarse > 0:
        return coarse, coarse
    return coarse, distance(inverse_bounds(*b_ratio,b_log),inverse_bounds(*p_ratio,p_log))


def check(limit):
    assert log_bounds(Q(B_FLOOR))[0] > Q(763,25)
    assert Q(13,25)*log_bounds(Q(2))[1] < Q(91,250)
    smallest = initials(12*limit)
    candidates = []
    for h,j,d,e in sorted(shapes(limit,smallest)):
        exp = {2:-2}
        for v in [h,j,d,e]:
            for p,k in factorization(v,smallest).items():
                exp[p] = exp.get(p,0)+k
        biggest, p, k = max((p**k,p,k) for p,k in exp.items())
        cofactor = (h*j*d*e//4)//biggest
        if cofactor > limit:
            continue
        B = h+j
        gmin = (2*B_FLOOR+B)//B
        gmin += (3*(d+e)-gmin)%4
        status, gmax = delta_test(h,j,d,e,gmin)
        rough = status in {'delta_above_exact_bound', 'admissible'}
        exact = status == 'admissible'
        coarse, gap = windows(h,j,d,e,gmin,gmax) if exact else (None,None)
        candidates.append(dict(h=h,J=j,D=d,E=e,cofactor=cofactor,prime=p,exponent=k,
                               rough=rough,exact=exact,delta_status=status,
                               scale_possible=gap is not None and gap<=0,
                               coarse_possible=coarse is not None and coarse<=0,
                               coarse_gap_scaled=(coarse*GAP_SCALE)//1 if coarse is not None else None,
                               scale_gap_scaled=(gap*GAP_SCALE)//1 if gap is not None else None))
    summary = dict(limit=limit, b_floor=B_FLOOR, geometry_and_cofactor_count=len(candidates),
                   rough_delta_count=sum(r['rough'] for r in candidates),
                   exact_delta_count=sum(r['exact'] for r in candidates),
                   gap_scale=GAP_SCALE,
                   smallest_certified_gap_scaled=min((r['scale_gap_scaled'] for r in candidates
                                                       if r['exact']), default=None),
                   coarse_scale_survivors=[r for r in candidates if r['coarse_possible']],
                   final_scale_survivors=[r for r in candidates if r['scale_possible']])
    return summary, candidates


def compare(summary, candidates, reference_path):
    def key(r):
        return r['h'],r['J'],r['D'],r['E']

    ref = json.loads(reference_path.read_text(encoding='utf-8-sig'))
    assert ref['limit'] == summary['limit']
    reference = {key(r) for r in ref['candidates']}
    assert len(reference) == len(ref['candidates'])
    independent = {key(r): r for r in candidates}
    assert reference <= independent.keys()
    rough = {key(r) for r in candidates if r['rough']}
    differences = []
    for h,j,d,e in sorted(reference-rough):
        status = independent[(h,j,d,e)]['delta_status']
        K = (j-h)**2
        differences.append(dict(h=h,J=j,D=d,E=e, reason=status,
                                K=K, K_squared_minus_16hJDE=K*K-16*h*j*d*e,
                                g_min=(2*B_FLOOR+h+j)//(h+j)))
    summary['comparison'] = dict(reference_count=len(reference),
                                 additional_rough_forms=[list(row) for row in sorted(rough-reference)],
                                 reference_forms_excluded_before_rough_delta=differences)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('limit', type=int, choices=[1000,10000,100000])
    parser.add_argument('--output', type=Path)
    parser.add_argument('--forms', type=Path)
    parser.add_argument('--reference', type=Path)
    args = parser.parse_args()
    summary, candidates = check(args.limit)
    if args.reference:
        compare(summary,candidates,args.reference)
    if args.forms:
        args.forms.write_text(json.dumps(candidates,indent=2)+'\n',encoding='utf-8')
    formatted = json.dumps(summary,indent=2)+'\n'
    if args.output:
        args.output.write_text(formatted,encoding='utf-8')
    print(formatted,end='')
