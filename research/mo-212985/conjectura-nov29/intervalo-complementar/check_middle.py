#!/usr/bin/env python3
"""Verify rational coefficients and locate the prime of rank 2(B-t)."""

import argparse
from fractions import Fraction as F
import json
from math import factorial, gcd, isqrt
from pathlib import Path
import subprocess


def verify_constants():
    z = F(1, 29)
    assert F(93, 200) + 120 * z**3 < F(1, 2)
    assert F(1, 8) > (F(41, 64) + F(53, 40)) * z + F(3, 8) * z**2 + z**3 / 4 + 80640 * z**5
    assert F(1, 2) + F(3, 8) * z + z**2 / 2 < F(52, 100)
    assert F(52, 100) / 2 + 2 * z < F(33, 100)
    for u, log_bound, reciprocal, cubic in (
        (F(52, 100), F(53, 100), F(54, 100), F(3)),
        (F(33, 100), F(34, 100), F(35, 100), F(11, 4)),
    ):
        assert u / (1 - u * z) < log_bound
        assert log_bound / (1 - log_bound * z**2) < reciprocal
        bound = reciprocal + (2 * reciprocal + reciprocal**2 * z**2) * z
        bound += F(1167, 500) * (1 + reciprocal * z**2)**3
        assert bound < cubic
    assert F(21, 16) - F(3, 2) * z - F(115, 64) * z**2 - F(9, 16) * z**3 > F(5, 4)
    assert F(13, 8) - F(17, 8) * z - F(23, 16) * z**2 - F(5, 4) * z**3 > F(3, 2)
    assert F(17, 8) + F(1167, 500) - F(42, 25) < F(14, 5)
    assert F(1, 2) - z / 8 > F(7, 15)
    assert F(1, 4) + (F(1167, 500) - F(21, 25)) * z < F(1, 3)


def log_floor(n):
    lower, upper = F(271828, 100000), F(271829, 100000)
    partial = sum(F(1, factorial(k)) for k in range(11))
    assert lower < partial < partial + F(12, 11 * factorial(11)) < upper
    k = 0
    while upper**(k + 1) <= n:
        k += 1
    assert lower**(k + 1) > n
    return k


def query(path, n, mode):
    output = subprocess.check_output([str(path.resolve()), str(n), mode, "--threads=2"], text=True)
    return int(output.strip())


def audit(b, primesum, primecount):
    def count(x):
        a = query(primecount, x, "--gourdon")
        assert a == query(primecount, x, "--deleglise-rivat")
        return a

    prime_mass = query(primesum, b, "--deleglise_rivat")
    lower = b * (b + 1) // 2 - prime_mass
    t = (isqrt(8 * lower + 1) - 1) // 2
    remainder = lower - t * (t + 1) // 2
    assert 0 <= remainder < b
    g = b - t
    n, a = count(b), count(t)
    v = query(primecount, 2 * g, "--nth-prime")
    assert count(v) == 2 * g and count(v - 1) == 2 * g - 1
    k = log_floor(b)
    assert k >= 29
    m = F(b + t, 2)
    assert t < m - F(2 * b, (k + 1)**2) < v < m - F(b, 2 * k**2)
    balance = n + a - 4 * g
    assert F(3 * b, 2 * k**3) < balance < F(14 * b, 5 * (k + 1)**3)
    den_tail = (n - a) // gcd(n - a, n - 2 * g)
    den_global = n // gcd(n, g)
    assert den_tail > F(k + 1, 6) and den_global > 3 * (k + 1)
    return {
        "B": b, "t": t, "P_B": prime_mass, "C_B_minus_T_t": remainder, "g": g, "floor_log_B": k,
        "pi_B": n, "pi_t": a, "prime_rank_2g": v, "twice_midpoint_minus_2v": b + t - 2 * v,
        "tail_count_left_including_v": 2 * g - a, "tail_count_right": n - 2 * g,
        "balance": balance, "tail_fraction_denominator": den_tail, "global_fraction_denominator": den_global,
    }


def main():
    if not __debug__:
        raise RuntimeError("run the verifier with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--primesum", type=Path)
    parser.add_argument("--primecount", type=Path)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--check", type=Path)
    args = parser.parse_args()
    if bool(args.primesum) != bool(args.primecount):
        parser.error("supply both oracle paths or neither")
    verify_constants()
    result = {"rational_coefficients_checked": True}
    if args.primesum:
        cuts = (4_000_000_000_000, 19_124_668_901_030, 50_000_000_000_000, 100_000_000_000_000)
        result["cuts"] = [audit(b, args.primesum, args.primecount) for b in cuts]
        exact = result["cuts"][1]
        assert exact["t"] == 18_804_014_192_964 and exact["C_B_minus_T_t"] == 0
    if args.check:
        assert result == json.loads(args.check.read_text(encoding="utf-8"))
    encoded = json.dumps(result, indent=2) + "\n"
    if args.output:
        args.output.write_text(encoded, encoding="utf-8")
    print(encoded)


if __name__ == "__main__":
    main()
