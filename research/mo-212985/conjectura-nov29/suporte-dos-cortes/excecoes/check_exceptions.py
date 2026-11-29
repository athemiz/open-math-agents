"""Enumerate the exceptional small lower factors using integer arithmetic."""

import argparse
from bisect import bisect_right
from fractions import Fraction
import json
from math import isqrt
from pathlib import Path


HERE = Path(__file__).resolve().parent


def sieve(limit):
    primes = bytearray(b"\1") * (limit + 1)
    primes[:2] = b"\0\0"
    for p in range(2, isqrt(limit) + 1):
        if primes[p]:
            primes[p*p:limit+1:p] = b"\0" * ((limit - p*p)//p + 1)
    return [p for p, flag in enumerate(primes) if flag]


def powers(p, ceiling):
    result = []
    value = p
    while value < ceiling:
        result.append(value)
        value *= p
    return result


def is_power_of(n, p):
    if n <= 1:
        return False
    while n % p == 0:
        n //= p
    return n == 1


def prime_power_base(n, primes):
    assert n > 1
    for p in primes:
        if p*p > n:
            return n
        if n % p == 0:
            return p if is_power_of(n, p) else None
    raise AssertionError("Prime list too short")


def prime_divisors(n, primes):
    for p in primes:
        if p*p > n:
            break
        if n % p == 0:
            yield p
            while n % p == 0:
                n //= p
    if n > 1:
        yield n


def fits(h, J, L, W):
    if J <= 116*h or min(L, W) <= 2*J or 2*max(L, W) >= 3*min(L, W):
        return False
    if h * max(L, W)**2 >= J**3:
        return False
    log2_upper = ((J+h-1)//h - 1).bit_length()
    return 10 * abs(16*h*L*W - J**3) <= 21 * log2_upper * h * J**2


def h1_pure_lower(primes):
    rows = []
    survivors = []
    reverse_survivors = []
    reverse_candidates = 0
    for beta in range(7, 38):
        J = 2**beta
        bases = list(prime_divisors(J-1, primes))
        candidates = 0
        for b in bases:
            upper_powers = powers(b, isqrt(J**3)+1)
            position = bisect_right(upper_powers, isqrt(J**3//32))
            if position == len(upper_powers):
                continue
            L = upper_powers[position]
            if 32*L*L >= 4*J**3:
                continue
            candidates += 1
            for sign in (-1, 1):
                W = L - sign*(J-1)
                if not fits(1, J, L, W) or W % 2:
                    continue
                low_bit = W & -W
                if low_bit < J and is_power_of(W//low_bit, b):
                    survivors.append((b, 1, J, L, W))
        # Independently start with the full power b^eta in the even upper factor.
        for b in bases:
            odd_part = b
            while (J-1) % odd_part == 0:
                for delta in range(1, beta):
                    W = odd_part << delta
                    if 2*J < W and W*W < J**3:
                        reverse_candidates += 1
                        for sign in (-1, 1):
                            L = W + sign*(J-1)
                            if fits(1, J, L, W) and is_power_of(L, b):
                                reverse_survivors.append((b, 1, J, L, W))
                odd_part *= b
        rows.append({"beta": beta, "prime_bases_from_J_minus_1": bases, "near_powers": candidates})
    assert sorted(survivors) == sorted(reverse_survivors)
    return {"rows": rows, "reverse_candidates": reverse_candidates, "survivors": survivors}


def two_odd_primes_with_pure_parts(primes):
    counts = []
    survivors = []
    for coefficient, log2_R_upper in ((1, 16), (2, 24)):
        J_max = 2**(log2_R_upper+1)
        prime_cap = 2**(log2_R_upper//2)//coefficient
        checked_J = checked_upper = 0
        for b in (q for q in primes if 3 <= q < prime_cap):
            for J in powers(b, J_max):
                if J <= 232:
                    continue
                checked_J += 1
                L = coefficient * b * J
                while 2*L*L < J**3:
                    checked_upper += 1
                    for sign in (-1, 1):
                        W = L - sign*(J-2)
                        if not fits(2, J, L, W):
                            continue
                        if coefficient == 1 and W % 4 != 2:
                            continue
                        other_base = prime_power_base(W//(3-coefficient), primes)
                        if other_base is not None and other_base != 2 and other_base != b:
                            survivors.append((b, 2, J, L, W))
                    L *= b
        counts.append({
            "shared_upper_coefficient": coefficient, "log2_R_upper": log2_R_upper,
            "lower_powers_checked": checked_J, "upper_powers_checked": checked_upper,
        })
    return {"rows": counts, "survivors": survivors}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=HERE/"exceptions.json")
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    assert 8**4 < 116*3**4
    assert 80**8 < 2**38 * 3**8
    assert Fraction(16000, 999) * (Fraction(5, 4) + Fraction(9, 256) + Fraction(1, 2560)) < 21
    assert 15 < 16 / (Fraction(51, 50) * Fraction(1001, 1000))
    assert 16 * Fraction(51, 50) / Fraction(999, 1000) < 17
    primes = sieve(400_000)
    result = {
        "h1_pure_lower": h1_pure_lower(primes),
        "h2_pure_parts": two_odd_primes_with_pure_parts(primes),
    }
    if args.write:
        args.out.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    else:
        assert result == json.loads(args.out.read_text(encoding="utf-8"))
    print(json.dumps({
        "h1_pure_lower_base_occurrences": sum(
            len(row["prime_bases_from_J_minus_1"]) for row in result["h1_pure_lower"]["rows"]
        ),
        "h1_pure_lower_survivors": result["h1_pure_lower"]["survivors"],
        "h2_pure_parts": result["h2_pure_parts"],
    }, indent=2))


if __name__ == "__main__":
    main()
