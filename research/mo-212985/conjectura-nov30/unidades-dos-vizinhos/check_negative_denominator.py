"""Check the exact negative norm and prime-step examples for d = 150641."""

import argparse
from math import isqrt
from pathlib import Path
import subprocess


def is_prime(n):
    if n == 2:
        return True
    return n > 2 and n % 2 != 0 and all(
        n % f for f in range(3, isqrt(n) + 1, 2)
    )


def reduced_negative_solutions(a, d, bound):
    solutions = []
    for m in range(1, bound + 1, 2):
        for y in range(1, isqrt(m*m // a) + 1, 2):
            x_squared = d*y*y-m*m
            if x_squared < 0:
                continue
            x = isqrt(x_squared)
            if x*x == x_squared:
                solutions.append((m, x, y))
    return solutions


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--primesum", type=Path, help="optional primesum executable")
    args = parser.parse_args()
    a, j = 97, 4
    b = a*j*j + 1
    d = a*b
    assert d == 150641 and all(map(is_prime, (a, b, 53, 79, 1459)))
    assert d % 3 == 2 and (2*a*j*j+1)**2 - d*(2*j)**2 == 1
    assert 390**2 - d == 1459 and 42**2 - d == -53**3
    assert 380**2 - d == -79**2
    assert 97*9 + 8*388*3-16 == 10169 > 79**2
    assert 56**2 < a+8*388-16 < 57**2 and a+16*388-64 == 79**2
    assert reduced_negative_solutions(a, d, 79) == [(79, 380, 1)]
    assert max(53, 79) < a

    p, q = 354658075803637, 354658075803659
    assert p+q == 2**22 * 3**7 * 53 * 1459
    assert is_prime(p) and is_prime(q)
    assert all(not is_prime(n) for n in range(p+2, q, 2))
    prime_sum = 1906119108112356577691344664
    assert (8*prime_sum+1) % 3 == 2
    if args.primesum:
        for algorithm in ("--deleglise_rivat", "--lmo"):
            output = subprocess.check_output(
                [str(args.primesum.resolve()), str(p), algorithm, "--threads=2"],
                text=True,
            )
            assert int(output.strip()) == prime_sum
    print("Minimum odd negative-norm denominator: 79.")
    print(f"Consecutive primes {p}, {q}; odd support 3, 53, 1459.")
    print(f"Prime-prefix sum recomputed by both algorithms: {bool(args.primesum)}.")


if __name__ == "__main__":
    main()
