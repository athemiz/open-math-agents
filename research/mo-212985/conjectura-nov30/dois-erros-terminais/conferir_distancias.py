"""Compare the four error formulas with direct lower-prefix brackets."""

from bisect import bisect_left
from decimal import Decimal
import json
from math import isqrt
from pathlib import Path


CATALOG = (Path(__file__).resolve().parents[2] / "conjectura-nov29" /
           "niveis-do-deficit" / "catalogo" / "catalog.json")


def triangle(t):
    return t * (t + 1) // 2


def floor_index(target):
    return (isqrt(8 * target + 1) - 1) // 2


def prime_divisors(limit):
    marked = bytearray(limit + 1)
    for q in range(2, isqrt(limit) + 1):
        if not marked[q]:
            start = q * q
            marked[start::q] = b"\x01" * (1 + (limit - start) // q)
    return [q for q in range(2, limit + 1) if not marked[q]]


def offsets(row, divisors):
    b, t, p, excess = (row[k] for k in ("B", "t", "p", "E"))
    y = triangle(t)
    lower_prime = int(row["preceding_prime_sum"])
    upper_prime = int(row["P_p"])
    assert lower_prime == y + excess - p and upper_prime == y + excess
    assert triangle(b) - int(row["P_B"]) == y
    indices = range(floor_index(lower_prime) + 1, floor_index(upper_prime) + 1)
    k_max = max(abs(index - t) for index in indices)
    reach = 2 * k_max + 4
    nonprimes = []
    for candidate in range(b - reach, b + reach + 1):
        for q in divisors:
            if q * q > candidate:
                break
            if candidate % q == 0:
                nonprimes.append(candidate)
                break

    anchor = nonprimes.index(b)
    masses = [y] * len(nonprimes)
    for j in range(anchor + 1, len(nonprimes)):
        masses[j] = masses[j - 1] + nonprimes[j]
    for j in range(anchor - 1, -1, -1):
        masses[j] = masses[j + 1] - nonprimes[j + 1]

    result = []
    for index in indices:
        k = index - t
        target = triangle(index)
        upper = bisect_left(masses, target)
        lower_error = target - masses[upper - 1], masses[upper] - target
        if k > 0:
            extra = sum(nonprimes[anchor + i] - b - i for i in range(1, k + 1))
            nearest = k * (b - t) + extra
            assert upper == anchor + k
            assert lower_error == (nonprimes[upper] - nearest, nearest)
        elif k < 0:
            extra = sum(b - nonprimes[anchor - i] - i for i in range(-k))
            nearest = -k * (b - t) - extra
            assert upper == anchor + k + 1
            assert lower_error == (nearest, nonprimes[upper] - nearest)
        else:
            nearest = 0
            assert upper == anchor and lower_error == (b, 0)
        assert nearest == min(lower_error)
        assert k == 0 or nearest >= b - t
        upper_error = target - lower_prime, upper_prime - target
        assert upper_error == (p - excess + target - y, excess - target + y)
        result.append((k, *upper_error, *lower_error))
    radius = Decimal(b) / (5 * Decimal(b).ln().sqrt())
    eligible = [k for k, p_minus, p_plus, c_minus, c_plus in result
                if max(min(p_minus, p_plus), min(c_minus, c_plus)) <= radius]
    assert len(eligible) <= 1
    return result, eligible


def main():
    rows = [row for row in json.loads(CATALOG.read_text(encoding="utf-8"))["rows"]
            if row["B"] >= 34]
    divisors = prime_divisors(isqrt(max(row["B"] for row in rows)) + 1)
    triangles = 0
    eligible_count = 0
    for row in rows:
        intervals, eligible = offsets(row, divisors)
        triangles += len(intervals)
        eligible_count += len(eligible)
        if eligible:
            print(f"B={row['B']}, eligible={eligible}")
        if row == rows[-1]:
            print(f"B={row['B']}, eligible={eligible}")
            for interval in intervals:
                print(interval)
    print(f"verified_hits={len(rows)}, verified_triangles={triangles}, "
          f"eligible_count={eligible_count}")


if __name__ == "__main__":
    main()
