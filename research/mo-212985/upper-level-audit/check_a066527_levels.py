"""Locate exact phase levels in the ten triangular prime-prefix jumps."""

import argparse
from fractions import Fraction
import json
from math import isqrt
from pathlib import Path


def prime_divisors_through(limit):
    flags = bytearray(b"\x01") * (limit + 1)
    flags[:2] = b"\x00\x00"
    for q in range(2, isqrt(limit) + 1):
        if flags[q]:
            flags[q*q::q] = bytes(1 + (limit - q*q) // q)
    return [q for q in range(2, limit + 1) if flags[q]]


def is_prime(n, small_primes):
    if n < 2:
        return False
    for q in small_primes:
        if q * q > n:
            return True
        if n % q == 0:
            return False
    return True


def triangle(n):
    return n * (n + 1) // 2


def clipped_cells(row, trial):
    t, p = row["triangular_index"], row["terminal_prime"]
    b, excess = row["lower_anchor"], row["excess"]
    s = triangle(t)
    c = s + excess
    u = triangle(b) - c
    relative_count = 0
    assert 0 <= excess < b and is_prime(p, trial) and not is_prime(b, trial)
    while c > s - p:
        if is_prime(b, trial):
            u -= b
            relative_count -= 1
        else:
            low, high = max(s - p, c - b), min(s, c)
            if low < high:
                yield low, high, b, u, relative_count
            c -= b
        b -= 1
        assert c == triangle(b) - u


def floor_gap(s, u, q):
    """Return floor(q*(sqrt(8*(s+u)+1)-sqrt(8*s+1))/2)."""
    x, z = 8*s + 1, 8*(s + u) + 1
    guess = (isqrt(q*q*z) - isqrt(q*q*x) + 1) // 2

    def is_lower(k):
        remainder = q*q*(z - x) - 4*k*k
        return remainder >= 0 and remainder**2 >= 16*q*q*k*k*x

    assert is_lower(guess + 1) is False
    if is_lower(guess):
        return guess
    assert guess >= 1 and is_lower(guess - 1)
    return guess - 1


def strict_level_bounds(cells, q, s):
    """Count strict interior levels directly from the two endpoint phases."""
    low, _, _, u_left, k_left = cells[-1]
    gap_floor = floor_gap(low, u_left, q)
    remainder = 8*q*q*u_left - 4*gap_floor**2
    integral = remainder >= 0 and remainder**2 == 16*q*q*gap_floor**2*(8*low + 1)
    lower = q*k_left - gap_floor - int(not integral) + 1
    upper = -floor_gap(s, cells[0][3], q) - 1
    return lower, upper


def levels(cells, q, s):
    result = []
    for low, high, b, u, count in cells:
        first, last = floor_gap(high, u, q), floor_gap(low, u, q)
        for m in range(max(1, first), last + 1):
            h = Fraction(m, q)
            a = u / h - (h + 1) / 2
            shifted_index = a + h
            if a < 0:
                continue
            height = a * (a + 1) / 2
            if low < height <= high:
                assert b - 1 < shifted_index <= b
                assert shifted_index * (shifted_index + 1) / 2 == height + u
                result.append((height, b, u, h, q*count - m, s - height))
    return sorted(result)


def pack(q, level):
    height, b, u, h, label, distance = level
    return {"grid": q, "height": str(height), "lower_cutoff": b, "prime_sum_at_cutoff": u,
            "gap": str(h), "relative_phase_numerator": label, "distance_to_prime_sum": str(distance)}


def check(row, trial, max_grid):
    t, p = row["triangular_index"], row["terminal_prime"]
    s = triangle(t)
    cells = list(clipped_cells(row, trial))
    assert cells[0][1] == s and cells[-1][0] == s - p
    assert all(left[0] == right[1] for left, right in zip(cells, cells[1:]))
    integer_levels = [pack(1, level) for level in levels(cells, 1, s)]
    first_fractional = None
    first_last_grid_obstruction = None
    counts = []
    for q in range(1, max_grid + 1):
        earlier = [level for level in levels(cells, q, s) if level[0] < s]
        lower, upper = strict_level_bounds(cells, q, s)
        assert [level[4] for level in earlier] == list(range(lower, upper + 1))
        counts.append(len(earlier))
        if not earlier:
            continue
        last = earlier[-1]
        if first_fractional is None:
            first_fractional = next((pack(q, level) for level in earlier if level[4] % q), None)
        if first_last_grid_obstruction is None and q > 1 and last[4] % q != q - 1:
            first_last_grid_obstruction = pack(q, last)
    return {
        "p": p, "t": t, "jump": [s - p, s], "canonical_lower_cutoff": row["lower_anchor"],
        "lower_excess_at_endpoint": row["excess"], "lower_cells": len(cells),
        "integer_phase_levels": integer_levels,
        "first_grid_with_a_strictly_earlier_noninteger_phase": first_fractional,
        "first_grid_with_incompatible_last_strictly_earlier_phase": first_last_grid_obstruction,
        "strictly_earlier_levels_per_grid": counts,
    }


def main():
    research = Path(__file__).resolve().parent.parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--anchors", type=Path, default=research / "two_index_windows.json")
    parser.add_argument("--upper", type=Path, default=research / "listed_prime_power_partners.json")
    parser.add_argument("--max-grid", type=int, default=16)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if args.max_grid < 1:
        parser.error("--max-grid must be positive")
    anchors = json.loads(args.anchors.read_text(encoding="utf-8"))["known_anchors"]
    upper = json.loads(args.upper.read_text(encoding="utf-8"))["upper"]
    observed = [(row["terminal_prime"], row["triangular_index"], triangle(row["triangular_index"]))
                for row in anchors]
    assert observed == [(row["p"], row["a"], int(row["y"])) for row in upper]
    trial = prime_divisors_through(isqrt(max(row["terminal_prime"] for row in anchors)))
    rows = [check(row, trial, args.max_grid) for row in anchors]
    output = json.dumps({"max_grid": args.max_grid, "rows": rows}, indent=2) + "\n"
    if args.output:
        args.output.write_text(output, encoding="utf-8")
    else:
        print(output, end="")


if __name__ == "__main__":
    main()
