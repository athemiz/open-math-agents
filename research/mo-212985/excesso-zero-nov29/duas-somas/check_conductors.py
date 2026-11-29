from bisect import bisect_left
from cmath import exp, pi
from fractions import Fraction
from itertools import accumulate, combinations
from math import gcd, isqrt, prod


def triangular(t):
    return t * (t + 1) // 2


def sieve(limit):
    labels = bytearray(b'\x01') * (limit + 1)
    labels[:2] = b'\x00\x00'
    for q in range(2, isqrt(limit) + 1):
        if labels[q]:
            labels[q * q :: q] = bytes((limit - q * q) // q + 1)
    return labels


def pivot_residuals(x, height, primes, prime_sums, nonprime_sums):
    result = {}
    for t in range(x, 2 * x):
        value = triangular(t)
        p = bisect_left(prime_sums, value)
        b = bisect_left(nonprime_sums, value)
        residual = prime_sums[p] + nonprime_sums[b] - 2 * value
        if residual <= height:
            result[t] = primes[p], residual
    return result


def prime_residuals(x, height, primes, prime_sums, nonprimes, nonprime_sums):
    result = {}
    for p, upper_sum in zip(primes, prime_sums):
        t = (isqrt(8 * upper_sum + 1) - 1) // 2
        if not x <= t < 2 * x:
            continue
        value = triangular(t)
        if upper_sum - value > height:
            continue
        b = bisect_left(nonprime_sums, upper_sum)
        assert p > height and nonprimes[b - 1] > height
        if nonprime_sums[b - 1] >= value:
            b -= 1
        residual = upper_sum + nonprime_sums[b] - 2 * value
        if residual <= height:
            assert t not in result
            result[t] = p, residual
    return result


def kernel(u, factors):
    return Fraction(prod(q * (u % q == 0) - 1 for q in factors), prod(factors))


def check(x, height, q_min, k, check_prime_order):
    labels = sieve(max(16 * x, 2 * q_min))
    primes = [p for p in range(1, len(labels)) if labels[p]]
    nonprimes = [b for b in range(1, len(labels)) if not labels[b]]
    prime_sums = list(accumulate(primes))
    nonprime_sums = list(accumulate(nonprimes))
    pivots = pivot_residuals(x, height, primes, prime_sums, nonprime_sums)
    if check_prime_order:
        assert pivots == prime_residuals(x, height, primes, prime_sums, nonprimes, nonprime_sums)
    residuals = [residual for _, residual in pivots.values()]
    pool = [q for q in primes if q_min <= q <= 2 * q_min]
    choices = list(combinations(pool, k))

    def mean_kernel(u):
        return sum(kernel(u, factors) for factors in choices) / len(choices)

    score = sum(mean_kernel(residual) for residual in residuals)
    second = sum(mean_kernel(a - b) for a in residuals for b in residuals)
    diagonal = sum(a == b for a in residuals for b in residuals)
    count = residuals.count(0)
    lam = mean_kernel(0)
    divisor_limit = 0
    while q_min ** (divisor_limit + 1) <= height:
        divisor_limit += 1
    eta = (Fraction(min(len(pool), divisor_limit), len(pool)) + Fraction(1, q_min)) ** k
    assert abs(score - lam * count) <= (len(residuals) - count) * eta
    assert abs(second - lam * diagonal) <= (len(residuals) ** 2 - diagonal) * eta

    direct_score, direct_second = 0, 0
    for factors in choices:
        modulus = prod(factors)
        for a in range(modulus):
            if gcd(a, modulus) != 1:
                continue
            value = sum(exp(2j * pi * (a * r % modulus) / modulus) for r in residuals)
            direct_score += value / modulus
            direct_second += abs(value) ** 2 / modulus
    assert abs(complex(score) - direct_score / len(choices)) < 1e-9
    assert abs(float(second) - direct_second / len(choices)) < 1e-9
    print(f'[{x}, {2 * x})  K={len(residuals)}  N={count}  Z={score}  second={second}')


if __name__ == '__main__':
    check(4, 4, 2, 2, False)
    check(2048, 630, 11, 2, True)
