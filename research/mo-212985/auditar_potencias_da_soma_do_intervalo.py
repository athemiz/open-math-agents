"""Check the power-of-two norm obstruction, its witnesses, and small prime prefixes."""

import argparse
from fractions import Fraction
from math import gcd, isqrt, prod


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def triangle(n):
    return n * (n + 1) // 2


def verify_power(e):
    k = e + 3
    n = (1 << k) + 1
    if k % 4 == 0 or k in (3, 10):
        if k == 3:
            x, y = 15, 21
        elif k == 10:
            x, y = 45, 55
        else:
            r = 1 << (k // 4)
            a = r * r + 1
            x, y = a + r, a + 2 * r
        t, b = (x - 1) // 2, (y - 1) // 2
        assert x % 2 == y % 2 == 1 and 0 < t < b
        assert b % 2 == 0 and b > 2 or b in (10, 27)
        assert 2 * x * x - y * y == n
        assert 2 * triangle(t) - triangle(b) == 1 << e
        return "center witness"

    if k % 2:
        ell, q, k0 = 3, k, 2
    else:
        ell, q, k0 = 5, k // 2, 4
    assert k0**q + 1 == n
    if q % ell:
        assert n % (ell * ell) == ell * (q % ell)
        return "inert prime of valuation one"

    s = k0 ** (q // ell)
    u, rem = divmod(n, s + 1)
    assert rem == 0 and s % 8 == 0 and u % (ell * ell) == ell
    v = u // ell
    assert gcd(v, n // v) == 1 and n % v == 0 and v % 8 == ell
    return "coprime factor with Jacobi character minus one"


def verify_small_prefixes():
    bound = 41
    primes = [q for q in range(2, 1328) if prime(q)]
    sums = {i: sum(q for q in primes if q <= i) for i in range(1, 1328)}
    # In six further positions at most two summands are prime.
    # T(b+6)-2P(b+6) minus T(b)-2P(b) is at least 2b-8.
    assert all(triangle(b) - 2 * sums[b] > 128 for b in range(26, 32))
    assert sums[bound] > triangle(25) - sums[25]
    hits = []
    for b in range(1, 26):
        if b in primes:
            continue
        y = triangle(b) - sums[b]
        for t in range(1, b + 1):
            if triangle(t) == y:
                hits.extend((b, t, p, y - sums[b]) for p in primes if p < bound and sums[p] == y)
    assert hits == [(9, 7, 11, 11)]

    # Actual close candidate with a triangular prime prefix and no harmonic cancellation.
    p, t, b = 1327, 516, 564
    y, u = sums[p], sums[b]
    assert y == triangle(t) == 133386 and u == 25800
    assert triangle(b - 1) - sums[b - 1] < y < triangle(b) - u
    interval = [q for q in primes if b < q <= p]
    interval_sum = sum(interval)
    primorial = prod(interval)
    reciprocals = sum((Fraction(1, q) for q in interval), Fraction(0))
    assert interval_sum == y - u == 107586 == 2 * 3**2 * 43 * 139
    assert reciprocals.denominator == (interval_sum * reciprocals).denominator == primorial
    print(f"Small true hits: {hits}")
    print(f"Close candidate p={p}, t={t}, b={b}: {len(interval)} primes, no harmonic cancellation")


def verify_cubes(limit):
    classes = {0, 1, 3, 8, 10, 11}
    for r in range(1, limit + 1):
        a = 2 * r + 1
        f = 4 * r * r - 2 * r + 1
        n = 8 * r**3 + 1
        assert a * f == n and f % 8 == a % 8
        if a % 3:
            assert gcd(a, f) == 1
            assert (a % 8 in (1, 7)) == (r % 12 in classes)
        else:
            assert f % 9 == 3 and gcd(f // 3, 3 * a) == 1
            assert (f // 3 % 8 in (1, 7)) == (r % 12 in classes)
            exponent, reduced = 0, a
            while reduced % 3 == 0:
                reduced //= 3
                exponent += 1
            n_exponent = exponent + 1
            assert n % 3**n_exponent == 0 and n % 3**(n_exponent + 1) != 0

    for r, x, y in [(1, 15, 21), (3, 17, 19), (8, 73, 81)]:
        t, b = (x - 1) // 2, (y - 1) // 2
        assert 0 < t < b and not prime(b)
        assert 2 * triangle(t) - triangle(b) == r**3
    assert 2 % 12 not in classes and (8 * 2**3 + 1) % 25 == 15
    assert 4 % 12 not in classes and (8 * 4**3 + 1) == 3**3 * 19
    assert 15 % 12 in classes and (8 * 15**3 + 1) == 13 * 31 * 67
    print(f"Cube checks through r={limit}; positive centers for r=1,3,8")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--max-exponent', type=int, default=256)
    args = parser.parse_args()
    if not __debug__ or args.max_exponent < 0:
        raise SystemExit('use a nonnegative limit and keep assertions enabled')
    counts = {}
    for e in range(args.max_exponent + 1):
        result = verify_power(e)
        counts[result] = counts.get(result, 0) + 1
    print(counts)
    verify_small_prefixes()
    verify_cubes(args.max_exponent)


if __name__ == '__main__':
    main()
