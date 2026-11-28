"""Verify the constructed first-power boundary example with an external primesum binary."""

import argparse
from math import isqrt
from subprocess import check_output


def triangular(n):
    return n * (n + 1) // 2


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--primesum", required=True)
    args = parser.parse_args()

    def prime_sum(n):
        return int(check_output([args.primesum, str(n), "-t2"], text=True).strip())

    p, b = 201_648_875_634_779, 36_001_000_455_700
    y, u = prime_sum(p), prime_sum(b)
    assert y - prime_sum(p - 1) == p
    assert b % 2 == 0 and b > 2
    assert triangular(b - 1) - u < y <= triangular(b) - u
    a = (isqrt(8 * y + 1) - 1) // 2
    a += triangular(a) < y
    assert a == 35_409_930_323_280
    m = p // b
    n, reconstructed = a + m, b + m
    yh = triangular(n) - p
    uh = triangular(reconstructed) - triangular(n)
    h, j = reconstructed - n, reconstructed + n + 1
    assert m == 5 and h * j == 2 * uh and (j - h) % 2 == 1
    assert 0 < h <= b < j <= 2 * b + 1
    assert (j - h) ** 2 - (8 * yh + 1) == 8 * p
    assert triangular(a - 1) < yh < triangular(a)
    assert triangular(b - 1) < yh + uh < triangular(b)
    assert triangular(b - 1) - u < yh < triangular(b) - u
    assert (yh - y, uh - u) == (247_956_995_232, -205_351_694_409)
    assert 1000 * max(abs(yh - y), abs(uh - u)) < 7 * b

    def twice_bound(k):
        return k * (2 * b + k + 1) + 2 * b - 2

    assert twice_bound(m - 1) < 2 * p <= twice_bound(m)
    print(f"p = {p}, A = {a}, B = {b}, displacement = {m}, errors = {yh-y}, {uh-u}")


if __name__ == "__main__":
    main()
