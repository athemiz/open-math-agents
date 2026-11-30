#!/usr/bin/env python3
"""Recompute the genuine diagonal sums and certify the Monsky ranks."""

from math import isqrt, prod


def triangular(n):
    return n * (n + 1) // 2


def prime_sum(n):
    # For each quotient v, retain the initial primes and integers with no
    # factor among the primes already processed. The integer 1 is absent.
    root = isqrt(n)
    quotients = sorted({n // i for i in range(1, root + 1)} | set(range(1, root + 1)), reverse=True)
    sums = {v: triangular(v) - 1 for v in quotients}
    for p in range(2, root + 1):
        prev = sums[p - 1]
        if sums[p] == prev:
            continue
        for v in quotients:
            if v < p * p:
                break
            sums[v] -= p * (sums[v // p] - prev)
    return sums[n]


def is_prime(n):
    return n >= 2 and all(n % q for q in range(2, isqrt(n) + 1))


def symbol(a, p):
    residue = pow(a, (p - 1) // 2, p)
    assert residue in (1, p - 1)
    return int(residue == p - 1)


def monsky(primes, even):
    size = len(primes)
    A = [[symbol(q, p) if j != i else 0 for j, q in enumerate(primes)]
         for i, p in enumerate(primes)]
    for i, row in enumerate(A):
        row[i] = sum(row) % 2
    plus = [[symbol(2, p) if i == j else 0 for j in range(size)]
            for i, p in enumerate(primes)]
    if even:
        lower_right = [[symbol(-1, p) if i == j else 0 for j in range(size)]
                       for i, p in enumerate(primes)]
        upper_right = [[a ^ b for a, b in zip(row, diag)] for row, diag in zip(A, plus)]
        lower_left = list(zip(*upper_right))
        return [left + right for left, right in zip(plus, upper_right)] + [
            list(left) + right for left, right in zip(lower_left, lower_right)
        ]
    minus = [[symbol(-2, p) if i == j else 0 for j in range(size)]
             for i, p in enumerate(primes)]
    top = [[a ^ b for a, b in zip(row, diag)] + diag for row, diag in zip(A, plus)]
    bottom = [diag + [a ^ b for a, b in zip(row, off)]
              for row, diag, off in zip(A, plus, minus)]
    return top + bottom


def rank_f2(matrix):
    rows = [sum(bit << index for index, bit in enumerate(row)) for row in matrix]
    pivots = {}
    for row in rows:
        while row:
            column = row.bit_length() - 1
            if column not in pivots:
                pivots[column] = row
                break
            row ^= pivots[column]
    return len(pivots)


def check_diagonal(B, p, S, U, factors_u, factors_f, expected_rank):
    assert is_prime(p) and not is_prime(B)
    assert prime_sum(p) == S and prime_sum(B) == U
    assert S + U == triangular(B)
    X = 8 * S + 1
    V = X + 8 * U
    assert V == (2 * B + 1) ** 2
    F = 8 * S + 4 * U + 1
    assert U == prod(q ** exponent for q, exponent in factors_u.items())
    assert F == prod(q ** exponent for q, exponent in factors_f.items())
    assert V * V - X * X == 16 * U * F
    support = sorted(factors_u.keys() | factors_f.keys())
    assert all(map(is_prime, support))
    exponents = {q: factors_u.get(q, 0) + factors_f.get(q, 0) for q in support}
    primes = [q for q, exponent in exponents.items() if exponent % 2]
    d = prod(primes)
    square_root = prod(q ** (exponent // 2) for q, exponent in exponents.items())
    assert U * F == d * square_root ** 2
    matrix = monsky([q for q in primes if q != 2], d % 2 == 0)
    rank = rank_f2(matrix)
    assert rank == expected_rank
    if rank == len(matrix):
        assert isqrt(X) ** 2 != X
    else:
        assert S == 28 and X == 15 ** 2 and V == 19 ** 2 and d == 4981
    print(f"B={B} p={p} S={S} U={U} F={F} N={U * F}")
    print(f"d={d} | square root of N/d={square_root} | primes={primes}")
    print(f"Monsky rank {rank}/{len(matrix)}")
    for row in matrix:
        print(''.join(map(str, row)))


if __name__ == '__main__':
    check_diagonal(9, 11, 28, 17, {17: 1}, {293: 1}, 1)
    check_diagonal(142511, 482593, 9260197734, 894566082,
                   {2: 1, 3: 1, 113: 1, 1319419: 1}, {7: 1, 53: 1, 209325731: 1}, 12)
    check_diagonal(164637, 561199, 12374540078, 1178213125,
                   {5: 4, 31: 1, 60811: 1}, {3: 1, 5: 4, 37: 1, 1494907: 1}, 10)
    check_diagonal(4878612, 18991039, 11101148723618, 799281238960,
                   {2: 4, 5: 1, 9991015487: 1}, {3: 1, 5: 1, 7: 1, 876250616617: 1}, 8)
    check_diagonal(83961758, 357198967, 3325997869054417, 198790576151744,
                   {2: 6, 4871: 1, 637672501: 1},
                   {11: 1, 17: 1, 19: 1, 127051: 1, 60705371: 1}, 14)
