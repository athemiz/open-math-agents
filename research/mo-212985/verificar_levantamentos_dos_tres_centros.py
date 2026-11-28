"""Check the exact lifts at 28 and a real candidate with modulus 3^4."""

from fractions import Fraction
from math import factorial, gcd, isqrt, lcm
from subprocess import check_output
import argparse


PRIMESUM = 'primesum'


def prime_sum(endpoint):
    outputs = [int(check_output([str(PRIMESUM), str(endpoint), option, '-t1']))
               for option in ('--deleglise_rivat', '--lmo')]
    assert outputs[0] == outputs[1]
    return outputs[0]


def triangle(n):
    return n * (n + 1) // 2


def valuation(n, prime):
    assert n > 0
    count = 0
    while n % prime == 0:
        n //= prime
        count += 1
    return count


def check_actual(p, t, b, expected):
    assert p >= 3 and all(p % trial for trial in range(2, isqrt(p) + 1))
    y, u_prime = prime_sum(p), prime_sum(b)
    previous_u = prime_sum(b - 1)
    assert previous_u == u_prime
    assert triangle(t - 1) < y <= triangle(t)
    assert triangle(b - 1) - previous_u < y <= triangle(b) - u_prime
    e_t, e_b = triangle(t) - y, triangle(b) - y - u_prime
    a, c, w, n = 2 * t + 1, 2 * b + 1, 2 * p + 1, (p + 1) // 2
    m = gcd(w, a**2, c**2)
    assert (y, u_prime, m, e_t, e_b) == expected
    for center, value, excess in ((a, y, e_t), (c, y + u_prime, e_b)):
        assert 4 * (n + 2 * value) == w + center**2 - 8 * excess
        assert (n + 2 * value) % m == (-2 * excess) % m
    if e_t or e_b:
        assert tuple(valuation(value, 3) for value in (a, c, w, e_t, e_b)) == (2, 2, 5, 2, 3)
        print('p, real prime sums, M, excesses and 3-adic valuations:', p, expected, (2, 2, 5, 2, 3))
    else:
        pairs = []
        for value in (y, y + u_prime):
            divisor = gcd(value, n)
            assert (n + 2 * value) % (m * divisor) == 0
            pairs.append((n // divisor, (n + 2 * value) // (m * divisor)))
        assert pairs == [(3, 31), (2, 32)]
        first, second = (Fraction(*pair) for pair in pairs)
        assert (w // m) * (first - second) == Fraction(391, 496)
        assert lcm(first.denominator, second.denominator) == 496
        print('p, lifted fractions, scaled difference:', p, first, second, Fraction(391, 496))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--primesum', default='primesum', help='path to primesum 1.8')
    PRIMESUM = parser.parse_args().primesum
    assert sum(Fraction(27, 8)**k / factorial(k) for k in range(10)) > 29
    check_actual(11, 7, 9, (28, 17, 1, 0, 0))
    check_actual(7_655_107, 1_954_750, 2_028_514, (1_910_524_314_601, 146_910_055_626, 81, 444_024, 1_168_128))
