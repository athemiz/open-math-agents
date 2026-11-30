#!/usr/bin/env python3
"""Replay the two adjacent-modulus tests on the existing lower catalogue."""

import argparse
import json
from math import gcd, isqrt
from pathlib import Path


HERE = Path(__file__).resolve().parent
CATALOG = HERE.parents[1] / "conjectura-nov29/niveis-do-deficit/catalogo/catalog.json"


def triangle(n):
    return n * (n + 1) // 2


def prime_powers(n):
    q = 2
    while q * q <= n:
        exponent = 0
        while n % q == 0:
            exponent += 1
            n //= q
        if exponent:
            yield q, exponent
        q = 3 if q == 2 else q + 2
    if n > 1:
        yield n, 1


def screen(h, j, u, r, m, sign):
    common = gcd(u, r, m - sign)
    discriminant = 8 * sign + 1
    failures = []
    for q, exponent in prime_powers(common):
        modulus = q**exponent
        if q == 2:
            if sign == 1 and h % (2 * modulus) not in {0, 3 % (2 * modulus), -3 % (2 * modulus)}:
                failures.append([q, exponent, "dyadic_gap"])
            if sign == -1 and j % 2 == 0 and (h * h + 7) % (4 * modulus):
                failures.append([q, exponent, "dyadic_sum_branch"])
            continue
        if sign == -1 and q == 7:
            if exponent > 1 or h % 7 or j % 7:
                failures.append([q, exponent, "ramified_seven"])
        elif sign == -1 and q % 7 not in {1, 2, 4}:
            assert pow(-7, (q - 1) // 2, q) == q - 1
            failures.append([q, exponent, "negative_seven_nonsquare"])
        if sign == 1 and q == 3:
            gap_modulus = 3**max(1, exponent - 1)
            if h % gap_modulus not in {0, 3 % gap_modulus, -3 % gap_modulus}:
                failures.append([q, exponent, "ramified_three"])
        elif sign == 1 and h > 3 and modulus > h + 3:
            failures.append([q, exponent, "primary_factor_exceeds_gap"])
        sum_divisor = gcd(j, modulus)
        if (h * h - discriminant) % sum_divisor:
            failures.append([q, exponent, "odd_sum_branch"])
    return {"sign": sign, "common": common, "failures": failures}


def replay(catalog):
    rows = json.loads(catalog.read_text(encoding="utf-8"))["rows"]
    result = []
    for row in rows:
        b, t, m = (row[k] for k in ("B", "t", "p"))
        u, w, p_mass = (int(row[k]) for k in ("P_B", "preceding_prime_sum", "P_p"))
        y = triangle(t)
        assert y == triangle(b) - u and w < y <= p_mass == w + m
        if m <= 4091:
            primes = [n for n in range(2, m + 1) if all(n % d for d in range(2, isqrt(n) + 1))]
            assert primes[-1] == m and sum(primes[:-1]) == w
            assert sum(p for p in primes if p <= b) == u
        branches = [screen(b - t, b + t + 1, u, w - u, m, sign) for sign in (1, -1)]
        excluded = any(branch["failures"] for branch in branches)
        assert not excluded or w + m > y
        result.append({"B": b, "t": t, "m": m, "excess": w + m - y, "branches": branches})
    return result


def main():
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--catalog", type=Path, default=CATALOG)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--check", type=Path)
    args = parser.parse_args()
    result = replay(args.catalog)
    if args.check:
        assert result == json.loads(args.check.read_text(encoding="utf-8"))
    if args.output:
        args.output.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    excluded = [row["B"] for row in result if any(branch["failures"] for branch in row["branches"])]
    print(json.dumps({"checked": len(result), "excluded": excluded}))


if __name__ == "__main__":
    main()
