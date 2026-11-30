#!/usr/bin/env python3
"""Check the terminal-prime height comparison and the residue obstructions."""

from itertools import product
from math import gcd, isqrt


def odd_primes(limit):
    for q in range(3, limit + 1, 2):
        if all(q % d for d in range(3, isqrt(q) + 1, 2)):
            yield q


def legendre(a, p):
    symbol = pow(a % p, (p - 1) // 2, p)
    return -1 if symbol == p - 1 else symbol


def add(k, p, left, right):
    if left is None:
        return right
    if right is None:
        return left
    x, y = left
    u, v = right
    a2, a4 = 3 * k + 2, 2 * k * k + 6 * k
    if x != u:
        slope = (y - v) * pow(x - u, -1, p) % p
    elif (y + v) % p == 0:
        return None
    else:
        slope = (3 * x * x + 2 * a2 * x + a4) * pow(2 * y, -1, p) % p
    w = (slope * slope - a2 - x - u) % p
    return w, (slope * (x - w) - y) % p


def check_group(k, p, roots, character, root_x, root_y):
    q0 = 0, 2 * k % p
    generator = (2 - 2 * k) % p, (2 * k - 4) % p
    points = {None}
    for x in range(p):
        rhs = (x + 2 * k) * (x + k) * (x + 2) % p
        if rhs in roots:
            y = roots[rhs]
            points.update(((x, y), (x, -y % p)))
    doubles = {add(k, p, pt, pt) for pt in points}
    fourths = {add(k, p, pt, pt) for pt in doubles}
    assert q0 in doubles and add(k, p, generator, generator) in fourths
    for y in (root_y, -root_y % p):
        r = root_x, y
        assert r in doubles
        if character == -1:
            difference = add(k, p, r, (q0[0], -q0[1] % p))
            assert difference not in fourths


def verify_residues():
    admissible, excluded_9, excluded_10 = [], [], []
    for p in odd_primes(10000):
        if any(legendre(a, p) != 1 for a in (2, 3, 5, -7)):
            continue
        admissible.append(p)
        roots = {r * r % p: r for r in range(p)}
        r2, r10, r35 = (roots[a % p] for a in (2, 10, -35))
        character9 = legendre(2 - r2, p)
        character10 = legendre((10 - r35) * (2 - r2) * (10 - r10), p)
        assert (character9 == 1) == (p % 16 in (1, 15))
        assert {legendre((10 - s * r35) * (2 - t * r2) * (10 - u * r10), p)
                for s, t, u in product((-1, 1), repeat=3)} == {character10}
        check_group(9, p, roots, character9, 18 % p, 36 * roots[15 % p] % p)
        check_group(10, p, roots, character10, -20 * pow(3, -1, p) % p,
                    20 * pow(9, -1, p) * roots[-42 % p] % p)
        if character9 == -1:
            excluded_9.append(p)
        if character10 == -1:
            excluded_10.append(p)
    assert len(excluded_9) == 32 and len(excluded_10) == 34
    assert 71 in excluded_9 and 71 in excluded_10
    assert 239 % 16 == 15 and 239 in excluded_10
    print(f"Finite group check through 10000: {len(admissible)} admissible primes, "
          f"{len(excluded_9)} four-divisibility obstructions in k=9, "
          f"{len(excluded_10)} in k=10.")


def verify_height_comparison():
    a, b = 883119105289, 888388693921
    A, C, H = 2 * a * a - b * b, 2 * b * b - a * a, 9 * b * b - 8 * a * a
    assert a < b and a % 2 == b % 2 == 1 and gcd(a, b) == 1
    assert isqrt(A)**2 == A and isqrt(H)**2 == H and isqrt(C)**2 < C
    assert b * b - 1 > 80 * (b * b - a * a)
    assert C == 798569588846876576934961 < 2**80
    print("The surviving primitive direction has F < 2^80 and requires B > exp(80).")


if __name__ == "__main__":
    verify_height_comparison()
    verify_residues()
