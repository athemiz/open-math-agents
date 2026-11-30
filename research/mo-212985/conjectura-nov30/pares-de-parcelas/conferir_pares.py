#!/usr/bin/env python3
"""Certify prime summand pairs at the genuine diagonal overlaps."""

import argparse
import json
from math import isqrt, prod
from pathlib import Path
from subprocess import check_output


WITNESSES = {
    414: (431, 11, 5),
    423: (457, 31, 7),
    142511: (142529, 11, 4),
    164637: (164683, 13, 10),
    4031808: (4031879, 11, 1),
    4878612: (4878617, 11, 6),
    14793444: (14793511, 11, 6),
    83961758: (83961853, 11, 3),
    77569266495: (77569266517, 19, 5),
    310800308114: (310800308201, 13, 5),
    499848655087: (499848655217, 37, 15),
}

# (d, certifying pairs, certifying triples) in the full small intervals.
EXPECTED = {
    414: [(2, 45, 98), (3, 42, 90), (5, 41, 94), (7, 31, 62),
          (11, 45, 103), (13, 30, 60), (17, 31, 62), (19, 40, 90),
          (23, 48, 105), (29, 46, 99), (31, 47, 102)],
    423: [(2, 42, 91), (3, 42, 82), (5, 31, 62), (7, 64, 102),
          (11, 22, 46), (13, 48, 98), (17, 45, 100), (19, 29, 58),
          (23, 43, 86), (29, 29, 60), (31, 26, 52)],
}

SAMPLES = {
    77569266495: (23, 77569268123),
    310800308114: (24, 310800309791),
    499848655087: (13, 499848656911),
}


def primes_through(limit):
    sieve = bytearray(b'\x01') * (limit + 1)
    sieve[:2] = b'\x00\x00'
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            sieve[p * p::p] = b'\x00' * ((limit - p * p) // p + 1)
    return [value for value, flag in enumerate(sieve) if flag]


def exact_factors(n, primes):
    factors = []
    for q in primes:
        if q * q > n:
            break
        if n % q:
            continue
        exponent = 0
        while n % q == 0:
            n //= q
            exponent += 1
        factors.append((q, exponent))
    if n > 1:
        factors.append((n, 1))
    return factors


def is_prime(n, primes):
    return n >= 2 and exact_factors(n, primes) == [(n, 1)]


def primes_in_interval(lower, upper, primes):
    sieve = bytearray(b'\x01') * (upper - lower + 1)
    for q in primes:
        if q * q > upper:
            break
        start = max(q * q, (lower + q - 1) // q * q)
        if start <= upper:
            sieve[start - lower::q] = b'\x00' * ((upper - start) // q + 1)
    return [lower + index for index, flag in enumerate(sieve) if flag]


def inert(d, ell):
    return ell > 2 and pow(-d, (ell - 1) // 2, ell) == ell - 1


def full_count(B, Y, X, primes):
    left = [q for q in primes if q <= 31]
    right = [q for q in primes if B < q <= 2 * B]
    assert len(right) == 64 and len(left) == 11
    counts = []
    certified_R = set()
    for d in left:
        pairs = triples = 0
        for R in right:
            value = Y * Y + d * X * R * R
            factors = exact_factors(value, primes)
            assert prod(q ** exponent for q, exponent in factors) == value
            witnesses = [q for q, exponent in factors if exponent == 1 and inert(d, q)]
            if witnesses:
                pairs += 1
                triples += len(witnesses)
                certified_R.add(R)
            else:
                assert not any(exponent % 2 and inert(d, q) for q, exponent in factors)
        counts.append((d, pairs, triples))
    assert counts == EXPECTED[B] and certified_R == set(right)
    print(f'full B={B}: {len(left) * len(right)} pairs tested, '
          f'{sum(n for d, n, k in counts)} certified pairs, '
          f'{sum(k for d, n, k in counts)} certifying triples')
    for d, pairs, triples in counts:
        print(f'  d={d}: {pairs} pairs, {triples} triples')


def sample(B, Y, X, primes):
    bounded_witnesses = [ell for ell in primes if ell <= 199 and inert(5, ell)]
    right = primes_in_interval(B + 1, B + 4096, primes)[:64]
    assert len(right) == 64 and right[-1] <= 2 * B
    count = 0
    for R in right:
        value = Y * Y + 5 * X * R * R
        if any(value % ell == 0 and value % (ell * ell) != 0 for ell in bounded_witnesses):
            count += 1
    assert (count, right[-1]) == SAMPLES[B]
    print(f'sample B={B}: {count}/64 for d=5, ell<=199, last R={right[-1]}')


def verify_prime_sums(binary, B, p, S):
    U = B * (B + 1) // 2 - S
    for cutoff, expected in ((B, U), (p, S)):
        for method in ('--deleglise_rivat', '--lmo'):
            result = check_output([str(binary), str(cutoff), method, '--threads=1'], text=True)
            assert int(result) == expected


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--primesum', type=Path)
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[2]
    with (root / 'cross248_controls.json').open(encoding='utf8') as archived:
        controls = json.load(archived)['recorded_overlaps']
    assert {row['B'] for row in controls} == WITNESSES.keys() | {4, 9}
    limit = isqrt(847 ** 2 + 31 * 593113 * 846 ** 2)
    primes = primes_through(limit)
    assert max(row['p'] for row in controls) < limit ** 2

    for row in controls:
        B, p, S = row['B'], row['p'], row['Y']
        Y, X = 2 * B + 1, 8 * S + 1
        assert not is_prime(B, primes) and is_prime(p, primes)
        if p <= limit:
            assert sum(q for q in primes if q <= p) == S
            assert B * (B + 1) // 2 - sum(q for q in primes if q <= B) == S
        if args.primesum:
            verify_prime_sums(args.primesum.resolve(), B, p, S)
        if B == 4:
            assert p == 3 and p < B
            continue
        if B == 9:
            assert (p, S, Y, X) == (11, 28, 19, 225)
            right = [q for q in primes if B < q <= min(2 * B, p)]
            assert right == [11]
            for d in (q for q in primes if q <= B):
                value = Y * Y + d * X * right[0] ** 2
                assert value == 19 ** 2 + d * 165 ** 2
                assert all(exponent % 2 == 0 or not inert(d, q)
                           for q, exponent in exact_factors(value, primes))
                print(f'norm B=9 d={d} R=11 N={value}')
            continue

        R, ell, unit = WITNESSES[B]
        assert 5 <= B < R <= 2 * B < p and is_prime(R, primes)
        assert is_prime(ell, primes) and inert(5, ell)
        assert (Y * Y + 5 * X * R * R) % (ell * ell) == ell * unit
        assert 1 <= unit < ell
        print(f'witness B={B} p={p} d=5 R={R} ell={ell} N/ell mod ell={unit}')
        if B in EXPECTED:
            full_count(B, Y, X, primes)
        if B in SAMPLES:
            sample(B, Y, X, primes)


if __name__ == '__main__':
    main()
