#!/usr/bin/env python3
"""Check the Cassels pairing of the marked congruent-number class."""

from itertools import product
from math import gcd, prod
from pathlib import Path
from runpy import run_path


area = run_path(Path(__file__).resolve().parents[1] / 'familia-no-salto' / 'check_area.py')


def legendre(a, p):
    result = pow(a, (p - 1) // 2, p)
    return -1 if result == p - 1 else result


def valuation_unit(a, p):
    assert a != 0
    valuation = 0
    while a % p == 0:
        a //= p
        valuation += 1
    return valuation, a


def hilbert(a, b, p):
    e, x = valuation_unit(a, p)
    f, y = valuation_unit(b, p)
    if p == 2:
        return (-1) ** (((x - 1) * (y - 1) // 4 + e * (y * y - 1) // 8
                         + f * (x * x - 1) // 8) % 2)
    return legendre((-1) ** (e * f) * pow(x, f, p) * pow(y, e, p), p)


def odd_root(a, p):
    assert legendre(a, p) == 1
    depth, odd = valuation_unit(p - 1, 2)
    nonsquare = next(b for b in range(2, p) if legendre(b, p) == -1)
    c = pow(nonsquare, odd, p)
    root = pow(a, (odd + 1) // 2, p)
    error = pow(a, odd, p)
    while error != 1:
        order = next(i for i in range(1, depth) if pow(error, 2 ** i, p) == 1)
        correction = pow(c, 2 ** (depth - order - 1), p)
        root = root * correction % p
        c = correction * correction % p
        error = error * c % p
        depth = order
    return root


def unit_roots(a, p, precision):
    if p == 2:
        roots = [1]
        for i in range(1, precision):
            roots = [b for r in roots for b in (r, r + 2 ** i)
                     if (b * b - a) % (2 ** (i + 1)) == 0]
        return [r for r in roots if r < 2 ** (precision - 1)]
    root = odd_root(a, p)
    for i in range(1, precision):
        modulus = p ** i
        root += modulus * ((a - root * root) // modulus * pow(2 * root, -1, p) % p)
    return [root, (-root) % p ** precision]


def locally_admissible(n, divisors, primes, two_adic_point):
    roots = (n, -n, 0)
    for p in primes:
        if p == 2:
            continue
        units = [i for i, d in enumerate(divisors) if d % p != 0]
        if len(units) == 3:
            assert all(legendre(d, p) == 1 for d in divisors)
        else:
            index, = units
            assert all(legendre((roots[index] - root) // p * pow(d // p, -1, p), p) == 1
                       for i, (root, d) in enumerate(zip(roots, divisors)) if i != index)
    x, h = two_adic_point
    for root, d in zip(roots, divisors):
        e, unit_numerator = valuation_unit(x - root * h * h, 2)
        f, unit_denominator = valuation_unit(d, 2)
        assert (e - f) % 2 == 0 and unit_numerator % 8 == unit_denominator % 8


def pairing(B, U, F, u, f, H, Z, auxiliary, local_two, prime_factors_u, prime_factors_f):
    n = u * f
    assert gcd(u, f) == 1 and H * H + Z * Z == 2 * f
    assert all(area['is_prime'](p) for p in prime_factors_u + prime_factors_f)
    assert prod(prime_factors_u) == u and prod(prime_factors_f) == f
    assert area['triangular'](B) * 8 + 1 == F + 4 * U
    assert F % f == 0 and U % u == 0
    a_scale, b_scale = area['isqrt'](F // f), area['isqrt'](U // u)
    assert F == f * a_scale ** 2 and U == u * b_scale ** 2
    assert all(n % d == 0 for d in auxiliary)
    assert area['isqrt'](prod(auxiliary)) ** 2 == prod(auxiliary)
    locally_admissible(n, auxiliary, prime_factors_u + prime_factors_f, local_two)

    a, b = (H + Z) // 2 * a_scale, (H - Z) // 2 * a_scale
    y0 = 2 * B + 1
    h0, r0, s0 = a * y0 + F, 2 * b * b_scale, (a + y0) * a_scale
    common = gcd(gcd(h0, r0), s0)
    h0, r0, s0 = h0 // common, r0 // common, s0 // common
    assert h0 * h0 + u * r0 * r0 == f * s0 * s0
    signs = []
    for p in (2,) + tuple(q for q in prime_factors_u if q > 2) + prime_factors_f:
        precision = 12 if p == 2 else 10 if p == 3 else 5
        modulus = p ** precision
        if p in prime_factors_f:
            z_values = unit_roots((2 * f - 1) % modulus, p, precision)
            r_values = unit_roots((f - 1) * pow(u, -1, modulus) % modulus, p, precision)
            s_values = [1]
        else:
            r = (2 if f % 8 == 5 else 4) if p == 2 else 1
            r_values = [r]
            z_values = unit_roots((1 + 2 * u * r * r) % modulus, p, precision)
            s_values = unit_roots((1 + u * r * r) * pow(f, -1, modulus) % modulus, p, precision)
        for r, z, s in product(r_values, z_values, s_values):
            values = [(2 * f * s - H - Z * z) % modulus, (z - 1) % modulus,
                      (h0 + u * r0 * r - f * s0 * s) % modulus]
            margin = 4 if p == 2 else 1
            if not all(values) or any(valuation_unit(v, p)[0] >= precision - margin for v in values):
                continue
            assert (z * z - 1 - 2 * u * r * r) % modulus == 0
            assert (z * z + 1 - 2 * f * s * s) % modulus == 0
            local = [hilbert(value, d, p) for value, d in zip(values, auxiliary)]
            signs.append(prod(local))
            print(f'p={p} symbols={local}')
            break
        else:
            raise AssertionError(f'local precision insufficient at {p}')
    return prod(signs)


def check(B, p, S, U, u, f, H, Z, auxiliary, local_two, prime_factors_u, prime_factors_f, expected):
    assert area['is_prime'](p) and not area['is_prime'](B)
    assert area['prime_sum'](B) == U and area['prime_sum'](p) == S
    assert area['triangular'](B) == S + U
    F = 8 * S + 4 * U + 1
    print(f'B={B} p={p} S={S} U={U} F={F}')
    actual = pairing(B, U, F, u, f, H, Z, auxiliary, local_two, prime_factors_u, prime_factors_f)
    assert actual == expected
    print(f'Cassels pairing={actual}')


if __name__ == '__main__':
    check(4, 3, 5, 5, 5, 61, 11, 1, (5, 5, 1), (1, 2), (5,), (61,), -1)
    check(4031808, 15592813, 7574780746329, 552959144007, 552959144007,
          62810082546661, 4887179, 10086409, (27595057442239997, 449139, 552959144007),
          (112, 1), (3, 17, 1201, 9027757), (149713, 419536597), 1)
    check(14793444, 59735051, 102581905748236, 6841094339054, 6841094339054,
          848019623342105, 36900659, -18286077, (1, 34, 34), (66, 1),
          (2, 17, 26431, 7612601), (5, 1935641, 87621581), -1)
    assert area['rank_f2'](area['monsky']([5, 17, 26431, 1935641, 7612601, 87621581], True)) == 7
