"""Possible prime gaps and actual triangular centers with matching neighbor squareclasses."""

import argparse
import json
import sys
from collections import Counter
from functools import lru_cache
from math import gcd, isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'inventario-classes'))
from axler_rows import bounds_on_sum, triangular

prime_bounds = lru_cache(maxsize=4096)(bounds_on_sum)
FRONT = 36_200_000_000_000


def upward(a, b):
    return -((-a) // b)


def squarefree_part(n):
    d = n
    for f in range(2, isqrt(n) + 1):
        while d % (f * f) == 0:
            d //= f * f
    return d


def pell_in_window(d, s, lo, hi):
    """Solve r²-db²=s² with lo<=r<=hi in consecutive unimodular bases."""
    root = isqrt(d)
    if d == 1:
        # (r-b)(r+b)=s². Positive r in this application exceeds s².
        for left in range(1, s + 1):
            if s*s % left:
                continue
            right = s*s // left
            if (right-left) % 2 == 0 and lo <= (left+right)//2 <= hi and right > left:
                yield (left+right)//2, (right-left)//2
        return
    b_lo = max(1, (lo-s) // (root+1))
    b_hi = hi // root
    m, den = root, d - root*root
    prev_p, cur_p, prev_q, cur_q = 1, root, 0, 1
    while cur_q <= b_hi:
        coeff = (root+m) // den
        next_p = coeff*cur_p + prev_p
        next_q = coeff*cur_q + prev_q
        if next_q > b_lo:
            A = cur_p*cur_p - d*cur_q*cur_q
            M = cur_p*prev_p - d*cur_q*prev_q
            bound = 2 + s*s // (2*root)
            for v in range(-bound, bound + 1):
                disc = d*v*v + A*s*s
                if disc < 0:
                    continue
                h = isqrt(disc)
                if h*h != disc:
                    continue
                for signed in {h, -h}:
                    u, rem = divmod(signed - M*v, A)
                    if rem:
                        continue
                    r = u*cur_p + v*prev_p
                    b = u*cur_q + v*prev_q
                    if cur_q <= b < next_q and lo <= r <= hi:
                        assert r*r - d*b*b == s*s
                        yield r, b
        m = coeff*den - m
        den = (d-m*m) // den
        prev_p, cur_p, prev_q, cur_q = cur_p, next_p, cur_q, next_q


def options(gap, s, position):
    lo = max(s+1,(2*s*(1 << (1000*gap//2776)))//gap)
    hi = upward(3*s*(1 << upward(1000*(gap+5),2772)),gap)
    d = squarefree_part(gap)
    factor = 1 if position == 0 else 2
    for K, b in pell_in_window(d, s, factor*lo + position*s, factor*hi + position*s):
        r, parity = divmod(K - position*s, factor)
        if parity or gcd(r, s) != 1 or r <= s:
            continue
        J, rem = divmod((2//factor)*isqrt(gap*d)*b, s)
        if not rem and J > FRONT:
            term = r*r - s*s if position == 0 else r*(r + position*s)
            assert s*s*J*J == 4*gap*term
            yield r, J


def isolate(gap, s, r, J, position):
    bottom, top = max(1, 2*(FRONT+1)-J+1), J//10 + 1
    if bottom > top:
        return 'below_frontier', None
    for _ in range(12):
        # Round the possible endpoints away from the interval, also if one of
        # its endpoints does not have the actual parity of h.
        b_min = (J+bottom-1)//2
        b_max = upward(J+top-1,2)
        imin = max(bottom, upward(2*prime_bounds(b_min)[0], J))
        imax = min(top, 2*prime_bounds(b_max)[1] // J)
        if imin > imax:
            return 'lower_mass', None
        if (imin, imax) == (bottom, top):
            break
        bottom, top = imin, imax
    t_min, t_max = (J-top-1)//2, upward(J-bottom-1, 2)
    # The true h² is (r-position*s)*L and e=s*L.
    weight = r-position*s
    base = 4*gap*weight*(r-s)
    den = 8*weight*s
    p_min = (base-(s*top)**2)//den
    p_max = upward(base-(s*bottom)**2,den)
    if p_max <= 5*FRONT:
        return 'below_upper_frontier', None
    assert p_min > 905_238_547
    y_min, y_max = triangular(t_min), triangular(t_max)
    u_min, u_max = prime_bounds(p_min)[0], prime_bounds(p_max)[1]
    if position == -1:
        u_min, u_max = u_min - p_max, u_max - p_min
    if position == 1:
        u_min, u_max = u_min + p_min + gap, u_max + p_max + gap
    if u_min > y_max or u_max < y_min:
        return 'upper_mass', None
    return 'open', dict(gap=gap, s=s, r=r, J=J, position=position,
                        h_min=bottom, h_max=top, p_min=p_min, p_max=p_max)


def run(cap):
    stats = Counter()
    by_position = {position: Counter() for position in (-1, 0, 1)}
    survivors = []
    for gap in range(2, cap+1, 2):
        for s in (1, 2, 4, 8):
            for position in (-1, 0, 1):
                for r, J in options(gap, s, position):
                    stats['models'] += 1
                    side, record = isolate(gap, s, r, J, position)
                    stats[side] += 1
                    by_position[position][side] += 1
                    if record:
                        survivors.append(record)
    return dict(cap=cap, stats=dict(stats), by_position=by_position, survivors=survivors)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--gap',type=int,default=1600)
    parser.add_argument('--out',type=Path)
    args=parser.parse_args()
    assert 2<=args.gap<=1600
    result=run(args.gap)
    if args.out:
        args.out.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8',newline='\n')
    print(result['stats'])
