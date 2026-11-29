import argparse
import hashlib
import json
import sys
from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR, localcontext
from math import gcd, isqrt
from pathlib import Path


FRONTIER = 36_200_000_000_000


def ratios(maximum_d, maximum_root):
    for d in range(2, maximum_d + 1):
        if any(d % (j * j) == 0 for j in range(2, isqrt(d) + 1)):
            continue
        rows = set()
        for da in range(1, d + 1):
            if d % da:
                continue
            db = d // da
            for u in range(1, maximum_root + 1):
                a = da * u * u
                smallest_v = isqrt((742 * a) // (767 * db)) + 1
                largest_v = isqrt((a - 1) // db)
                for v in range(smallest_v, largest_v + 1):
                    b = db * v * v
                    if gcd(a, b) == 1:
                        rows.add((a, b, u, v))
            for v in range(1, maximum_root + 1):
                b = db * v * v
                smallest_u = isqrt(b // da) + 1
                largest_u = isqrt((767 * b - 1) // (742 * da))
                for u in range(smallest_u, largest_u + 1):
                    a = da * u * u
                    if gcd(a, b) == 1:
                        rows.add((a, b, u, v))
        for row in sorted(rows):
            yield (d, *row)


def bounds(a, m):
    with localcontext() as context:
        context.prec = 70
        context.rounding = ROUND_FLOOR
        lower = (Decimal(a) / Decimal(m) + Decimal("0.50")).exp().next_minus()
        context.rounding = ROUND_CEILING
        upper = (Decimal(a) / Decimal(m) + Decimal("0.52")).exp().next_plus()
        return 2 * max(FRONTIER, int(lower)) + 1, 2 * int(upper) + 3


def audit_ratio(a, b):
    m = a - b
    low, high = bounds(a, m)
    radicand = a * b
    root = isqrt(radicand)
    p, q = 0, a
    previous, denominator = 1, 0
    count = 0
    survivors = []
    while True:
        coefficient = (root + p) // q
        previous, denominator = denominator, coefficient * denominator + previous
        if denominator > high:
            break
        p = q * coefficient - p
        q = (radicand - p * p) // q
        # The norm a*y^2 - b*x^2 for this convergent is (-1)^(n+1)*Q_(n+1).
        if count % 2 and denominator % 2 and m % q == 0:
            g = isqrt(m // q)
            center = g * denominator
            if g % 2 and g * g * q == m and low < center < high:
                center_squared, rem = divmod(b * center * center + m, a)
                other_center = isqrt(center_squared)
                assert rem == 0 and other_center * other_center == center_squared
                if other_center % 2:
                    survivors.append((center // 2, other_center // 2))
        count += 1
    return count, survivors


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("certificate", type=Path)
    args = parser.parse_args()
    certificate = json.loads(args.certificate.read_text(encoding="utf-8"))
    sys.set_int_max_str_digits(0)

    ledger = hashlib.sha256()
    convergents = 0
    count = 0
    survivors = []
    for d, a, b, u, v in ratios(certificate["maximumD"], certificate["maximumRoot"]):
        found, endpoints = audit_ratio(a, b)
        ledger.update(f"{d},{a},{b},{u},{v},{found}\n".encode("ascii"))
        convergents += found
        count += 1
        survivors.extend((d, a, b, *endpoint) for endpoint in endpoints)
    expected = [
        (row["D"], row["a"], row["b"], int(row["B"]), int(row["t"]))
        for row in certificate["survivors"]
    ]
    assert sorted(survivors) == sorted(expected)
    assert count == certificate["ratios"]
    assert convergents == certificate["convergents"]
    assert ledger.hexdigest() == certificate["ledgerSha256"]
    print(f"{count} ratios, {convergents} convergents, {len(survivors)} survivors")
    print(ledger.hexdigest())


if __name__ == "__main__":
    main()
