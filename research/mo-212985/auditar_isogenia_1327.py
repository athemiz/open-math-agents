"""Exact one-curve audit of the obstruction at p=1327."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product
from math import isqrt


def prime_divisors(n):
    n = abs(n)
    p = 2
    while p * p <= n:
        if n % p == 0:
            yield p
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        yield n


def squarefree_divisors(n):
    ps = list(prime_divisors(n))
    for use in product((0, 1), repeat=len(ps)):
        d = 1
        for p, selected in zip(ps, use):
            if selected:
                d *= p
        yield d
        yield -d


@cache
def local_squares(modulus):
    return {n*n % modulus for n in range(modulus)}


def permitted_modulo(d, a, b, p, k):
    modulus = p**k
    squares = local_squares(modulus)
    other = b//d
    # A primitive pair u,v has a unit coordinate. Scale so that this unit
    # is 1. The first chart permits all u, and the second has nonunit v.
    for u in range(modulus):
        u2 = u*u % modulus
        if (d*u2*u2+a*u2+other) % modulus in squares:
            return True
    for v in range(0, modulus, p):
        v2 = v*v % modulus
        if (d+a*v2+other*v2*v2) % modulus in squares:
            return True
    return False


def selmer_upper(a, b, moduli):
    survivors = []
    rejected = {}
    for d in sorted(squarefree_divisors(b)):
        if max(d, a, b//d) < 0:
            rejected[d] = "real"
            continue
        for p, k in moduli:
            if not permitted_modulo(d, a, b, p, k):
                rejected[d] = (p, k)
                break
        else:
            survivors.append(d)
    return survivors, rejected


def two_valuation(value):
    n = abs(value.numerator)
    d = value.denominator
    return (n & -n).bit_length() - (d & -d).bit_length()


def square_root(value):
    root = Fraction(isqrt(value.numerator), isqrt(value.denominator))
    assert root * root == value
    return root


def square_class(value):
    value = Fraction(value)
    n = value.numerator * value.denominator
    representative = -1 if n < 0 else 1
    for p in prime_divisors(n):
        exponent = 0
        while n % p == 0:
            n //= p
            exponent += 1
        if exponent % 2:
            representative *= p
    return representative


def check_point_and_torsion():
    A, B = 1067088, 1273488
    x = Fraction(1763482288, 154449)
    y = Fraction(7635150003174400, 60698457)
    lifts = (x, x+A, x+B)
    assert lifts[0]*lifts[1]*lifts[2] == y*y
    square_roots = [square_root(f/d) for f, d in zip(lifts, (43,43,1))]
    assert square_roots[0]*square_roots[1]*square_roots[2]*43 == y

    doubled = (x*x-A*B)**2/(4*y*y)
    assert two_valuation(doubled) == -2
    for f in (doubled, doubled+A, doubled+B):
        square_root(f)

    a, b = A//16, B//16
    torsion = {
        "O": (1, 1, 1),
        "T0": tuple(map(square_class, (a*b, a, b))),
        "TA": tuple(map(square_class, (-a, -a*(b-a), b-a))),
        "TB": tuple(map(square_class, (-b, a-b, (-b)*(a-b)))),
    }
    assert torsion == {"O": (1,1,1), "T0": (318989,66693,79593),
                       "TA": (-66693,-517,129), "TB": (-79593,-129,617)}
    assert [tuple(d % 8 for d in v) for v in torsion.values()] == [
        (1,1,1), (5,5,1), (3,3,1), (7,7,1)]
    assert tuple(d % 8 for d in (43,43,1)) == (3,3,1)
    for p, expected in ((7,8), (13,16)):
        assert a*b*(b-a) % p
        count = 1+sum((u*(u+a)*(u+b)-v*v) % p == 0
                      for u in range(p) for v in range(p))
        assert count == expected

    print("GP point square roots after dividing by classes 43, 43, 1:", square_roots)
    print("x(2G):", doubled, "with 2-valuation", two_valuation(doubled))
    print("nonidentity 2-torsion classes:", torsion)


if __name__ == "__main__":
    small, large = 1067088//16, 1273488//16
    a, b = -large+(small-large), (-large)*(small-large)
    first, rejected_first = selmer_upper(a, b, [(2,4), (5,2)])
    second, rejected_second = selmer_upper(-2*a, a*a-4*b, [(3,3), (11,2), (47,2)])
    assert first == [1, 129, 617, 79593]
    assert second == [1, 43]
    assert all(d % 8 == 1 for d in first)
    print("E possible squareclasses:", first, Counter(rejected_first.values()))
    print("Dual possible squareclasses:", second, Counter(rejected_second.values()))
    print("Product upper bound:", len(first)*len(second))
    check_point_and_torsion()
