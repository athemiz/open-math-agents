"""Recompute the continued-fraction certificate without the scanner's helpers."""

from argparse import ArgumentParser
from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR, localcontext
from fractions import Fraction
from hashlib import sha256
from itertools import permutations
from json import loads
from math import isqrt
from pathlib import Path


def log_bounds(integer_part, radicand, places):
    """Enclose the logarithm of integer_part + sqrt(radicand) on a decimal grid."""
    scale = 10**places
    point = integer_part * scale + isqrt(radicand * scale**2)
    with localcontext() as context:
        context.prec = places + len(str(integer_part)) + 25
        grid_step = Decimal(1).scaleb(-places)
        low = Decimal(point).scaleb(-places)
        high = Decimal(point + 1).scaleb(-places)
        # Decimal.ln is correctly rounded. Widen by much more than one ulp
        # before rounding each bound outward to the integer grid.
        lower = (low.ln() - grid_step).scaleb(places)
        upper = (high.ln() + grid_step).scaleb(places)
        return (
            int(lower.to_integral_value(rounding=ROUND_FLOOR)),
            int(upper.to_integral_value(rounding=ROUND_CEILING)),
        )


def check_pair(cutoff_log, target_log, cap, log_floor, scale):
    u_low, u_high = cutoff_log
    v_low, v_high = target_log
    low_num, low_den = u_low, v_high
    high_num, high_den = u_high, v_low
    old_p, old_q, p, q = 0, 1, 1, 0
    coefficients, survivors = [], []
    lower_count = wide_count = 0
    quality_scale = scale**2
    half = Fraction(1, 2)

    while True:
        term, low_remainder = divmod(low_num, low_den)
        high_term, high_remainder = divmod(high_num, high_den)
        assert term == high_term
        coefficients.append(term)
        old_p, p = p, term * p + old_p
        old_q, q = q, term * q + old_q
        if q > cap:
            break
        if len(coefficients) % 2:
            lower_count += 1
            low_quality = u_low * q * (q * u_low - p * v_high)
            high_quality = u_high * q * (q * u_high - p * v_low)
            assert low_quality > 0
            maximum = min(cap // q, isqrt((3 * quality_scale - 1) // (5 * low_quality)))
            for g in range(1, maximum + 1):
                n, m = q * g, p * g
                if n * u_high < log_floor or 5 * g**2 * high_quality <= 2 * quality_scale:
                    continue
                wide_count += 1
                low = Fraction(g**2 * low_quality, quality_scale)
                high = Fraction(g**2 * high_quality, quality_scale)
                allowance = Fraction(3 * scale, n * u_low)
                if low - allowance < half < high + allowance:
                    survivors.append((n, m))
        assert low_remainder and high_remainder
        low_num, low_den, high_num, high_den = high_den, high_remainder, low_den, low_remainder

    digest = sha256(",".join(map(str, coefficients)).encode("ascii")).hexdigest()
    return len(coefficients), lower_count, wide_count, digest, survivors


def pell_index(unit_center, exponent):
    previous, center = 1, unit_center
    for _ in range(1, exponent):
        previous, center = center, 2 * unit_center * center - previous
    return (center - 1) // 2


def audit(certificate):
    places = certificate["log_precision"] + 28
    scale = 10**places
    units = {}
    for d, x, y in certificate["units"]:
        assert d not in units and x > 1 and y > 0 and x**2 - 8 * d * y**2 == 1
        units[d] = x
    classes = {
        d for d in range(1, certificate["squarefree_bound"] + 1)
        if d != 2 and all(d % (j * j) for j in range(2, isqrt(d) + 1))
    }
    assert units.keys() == classes
    rows = certificate["pair_records"]
    assert len(rows) == certificate["ordered_pairs"] == len(classes) * (len(classes) - 1)
    assert {tuple(row[:2]) for row in rows} == set(permutations(classes, 2))
    cutoff = certificate["last_covered_cutoff"]
    cap = certificate["maximum_pell_exponent_n"]
    log_floor, _ = log_bounds(4 * cutoff, 0, places)
    logs = {d: log_bounds(x, x**2 - 1, places) for d, x in units.items()}
    actual = set()

    for db, dt, length, lower_count, wide_count, digest in rows:
        expected = (length, lower_count, wide_count, digest)
        *observed, survivors = check_pair(logs[db], logs[dt], cap, log_floor, scale)
        assert tuple(observed) == expected, (db, dt, observed, expected)
        for n, m in survivors:
            assert n * logs[db][1] <= 1024 * scale, "Expected exact cutoffs for every survivor"
            B, t = pell_index(units[db], n), pell_index(units[dt], m)
            if B > cutoff:
                actual.add((db, dt, n, m, B, t))

    fields = ("D_B", "D_t", "n", "m", "B", "t")
    expected = {tuple(hit[field] for field in fields) for hit in certificate["residual"]}
    assert len(expected) == len(certificate["residual"])
    assert actual == expected
    print(f"Verified {len(rows):,} ordered pairs, their coefficient hashes and {len(actual)} exact residual pairs.")


def main():
    if not __debug__:
        raise SystemExit("Run this certificate audit with assertions enabled.")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("certificate", nargs="?", type=Path, default=Path(__file__).with_name("residual_97.json"))
    args = parser.parse_args()
    audit(loads(args.certificate.read_text(encoding="utf-8")))


if __name__ == "__main__":
    main()
