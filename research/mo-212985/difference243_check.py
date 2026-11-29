"""Check every prime-power difference from the ten listed triangular prime prefixes."""

import argparse
import json
import subprocess
from functools import cache
from math import isqrt
from pathlib import Path


ANCHORS = (
    (4, 5), (7, 11), (516, 1327), (2904, 8539), (328777, 1207429),
    (171790983, 767241479), (1095997277, 5122568573),
    (9075459423, 44467195021), (693657303293, 3698556899839),
    (1643184242208, 8895645933511),
)


def triangle(n):
    return n * (n + 1) // 2


def odd_prime_power_factors(n):
    """Yield the distinct primes and exact exponents of a positive odd integer."""
    p = 3
    while p * p <= n:
        exponent = 0
        while n % p == 0:
            n //= p
            exponent += 1
        if exponent:
            yield p, exponent
        p += 2
    if n > 1:
        yield n, 1


def exponent_of(n, p):
    exponent = 0
    while n > 1 and n % p == 0:
        n //= p
        exponent += 1
    return exponent if n == 1 else None


def candidates(a, factors):
    for prime, u in factors:
        q = prime ** u
        cofactor = (2 * a + 1) // q
        possible = ((q, (cofactor + 1) // 2), (2 * q, cofactor + 2))
        for distance, tail_factor in possible:
            k = exponent_of(tail_factor, prime)
            if distance >= 3 and k is not None:
                b = a + distance
                value = triangle(b)
                exponent = 2 * u + k
                if value - triangle(a) != prime ** exponent:
                    raise RuntimeError("the prime-power formula failed")
                yield {"b": b, "value": value, "base": prime, "exponent": exponent}


def prime(n):
    return n >= 2 and all(n % d != 0 for d in range(2, isqrt(n) + 1))


def first_small_triangular_prefixes():
    prefixes = []
    total = 0
    for p in range(2, 1000):
        if prime(p):
            total += p
            root = isqrt(8 * total + 1)
            if root * root == 8 * total + 1:
                prefixes.append((p, total))
    return prefixes


def verify(primesum):
    @cache
    def prefix(n, mode):
        return int(subprocess.check_output([primesum, str(n), mode, "--threads=1"], text=True).strip())

    def exact_prefix(n):
        total = prefix(n, "--deleglise_rivat")
        if total != prefix(n, "--lmo"):
            raise RuntimeError(f"DR and LMO disagree at {n}")
        return total

    def exclude_candidate(value, lower):
        upper = 2 * lower
        while prefix(upper, "--deleglise_rivat") < value:
            upper *= 2
        while upper - lower > 1:
            midpoint = (lower + upper) // 2
            if prefix(midpoint, "--deleglise_rivat") < value:
                lower = midpoint
            else:
                upper = midpoint
        below, above = exact_prefix(lower), exact_prefix(upper)
        if not below < value < above or above - below != upper or not prime(upper):
            raise RuntimeError(f"candidate {value} lacks a strict prime-prefix bracket")
        if upper <= 10000:
            independent = sum(n for n in range(2, upper) if prime(n))
            if independent != below:
                raise RuntimeError(f"trial division failed to reproduce the prefix below {upper}")
        return {"lower_cut": lower, "lower_sum": below, "upper_cut": upper, "upper_sum": above}

    small = first_small_triangular_prefixes()
    if small != [(5, 10), (11, 28)]:
        raise RuntimeError(f"unexpected small triangular prefixes: {small}")
    anchors = []
    for a, p in ANCHORS:
        value = triangle(a)
        if not prime(p) or exact_prefix(p) != value:
            raise RuntimeError(f"a listed anchor is not a triangular prime prefix: {(a, p)}")
        factors = list(odd_prime_power_factors(2 * a + 1))
        rows = list(candidates(a, factors))
        for row in rows:
            row["prime_prefix_bracket"] = exclude_candidate(row["value"], p)
        anchors.append({"index": a, "terminal_prime": p, "value": value,
                        "factorization_of_2a_plus_1": factors, "candidates": rows})
    return {"triangular_prime_prefixes_below_1000": small,
            "prime_sum_algorithms": ["Deleglise-Rivat", "Lagarias-Miller-Odlyzko"],
            "anchors": anchors}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--primesum", required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    result = verify(args.primesum)
    args.out.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(f"{len(result['anchors'])} anchors, "
          f"{sum(len(row['candidates']) for row in result['anchors'])} strict brackets")
