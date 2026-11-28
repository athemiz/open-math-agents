"""Check both sides of each exact P=C match in a finite integer range."""

from bisect import bisect_left
from itertools import accumulate
from math import gcd, isqrt
from fractions import Fraction


def effective_windows():
    b = 36 * 10**12
    wheel = 2310
    phi = sum(gcd(i,wheel) == 1 for i in range(wheel))
    assert phi == 480
    for h, squares_only in [(31_000,False),(5_300_000,True)]:
        m = phi*((2*h+wheel-1)//wheel)
        eta = Fraction(6*h+1,2*b-1-4*h)
        assert (m*eta if squares_only else m*m*(2*eta+eta*eta)) < 1
    h = 18_600_000
    blocks = (h+wheel-1)//wheel
    weight = phi*(blocks*h-wheel*blocks*(blocks-1)//2)
    assert weight == 35_948_360_131_200 < b-h+1


def check(limit=100_000):
    prime = bytearray([1]) * (limit + 1)
    prime[:2] = b'\0\0'
    for d in range(2, isqrt(limit) + 1):
        if prime[d]:
            prime[d*d::d] = bytes((limit - d*d)//d + 1)
    sums = list(accumulate(n if yes else 0 for n, yes in enumerate(prime)))
    nonprime_sums = [n*(n+1)//2 - s for n, s in enumerate(sums)]
    matches = []
    for p, yes in enumerate(prime):
        if not yes:
            continue
        y = sums[p]
        b = bisect_left(nonprime_sums, y)
        if b >= limit or nonprime_sums[b] != y or b < 4:
            continue
        assert not prime[b] and nonprime_sums[b-1] < y
        h = isqrt(b)
        if h*h >= b-h+1:
            h -= 1
        assert h*h < b-h+1 and b+h <= limit
        for z in range(b-h, b+h+1):
            value = y+sums[z]
            root = isqrt(8*value+1)
            expected = sums[z] == sums[b] or (prime[b+1] and sums[z] == sums[b]+b+1)
            assert (root*root == 8*value+1) == bool(expected), (p,b,z)
        matches.append((p,b,bool(prime[b+1])))
    assert any(third for _,_,third in matches)
    assert any(not third for _,_,third in matches)
    return matches


if __name__ == '__main__':
    effective_windows()
    matches = check()
    print(f'Full lower windows checked at {len(matches)} exact P=C matches.')
    print('First P=C match of each type:', next(m for m in matches if m[2]),
          next(m for m in matches if not m[2]))
