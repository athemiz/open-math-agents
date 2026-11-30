"""Certify the constants and compare the Go prefix with exact rational arithmetic."""

import argparse
from fractions import Fraction
from math import gcd, isqrt
from pathlib import Path
import json
import subprocess
import sys


DIRECTORY = Path(__file__).resolve().parent
sys.path.insert(0, str(DIRECTORY.parent / "norma-excepcional"))
sys.path.insert(0, str(DIRECTORY.parent / "intervalo-da-excecao"))

from check_exceptional_norm import check_analytic_margins, ratio_bounds, reciprocal_model
from check_small_centers import B_LO, B_HI, L_LO, L_HI, exp_lower, exp_upper
from intervalo_da_excecao import cert, reciprocal_error


RATIO_LO = Fraction("257.77777536960")
RATIO_HI = Fraction("257.77777584964")
PELL_LO = 100_683_000 * 10**18
PELL_HI = 100_683_100 * 10**18
PRECISION = 10**100


def check_constants():
    check_analytic_margins()
    lower = Fraction("63.94541367")
    upper = Fraction("63.94541379")
    correction = Fraction("1e-20")
    eb = reciprocal_error(Fraction("65.44932"), Fraction("65.44933"))
    em = reciprocal_error(Fraction("67.54"), Fraction("67.56"))
    error = (eb + em + 3 * correction) / Fraction(".999") + correction
    assert cert.residual_bounds(lower)[1] < -error
    assert cert.residual_bounds(upper)[0] > error
    assert (RATIO_LO - 1)**2 / (4 * RATIO_LO) < lower - correction
    assert (RATIO_HI - 1)**2 / (4 * RATIO_HI) > upper + correction
    assert (2320 - 9 * RATIO_LO) * 10**11 == 2_167_360
    assert (2320 - 9 * RATIO_HI) * 10**11 == 1_735_324

    old_error = Fraction("2.65e-9")
    assert reciprocal_model(L_LO) + old_error < 1 + lower - correction
    assert reciprocal_model(L_HI) - old_error > 1 + upper + correction
    assert exp_lower(L_LO) > B_LO and exp_upper(L_HI) < B_HI
    beta_lo, beta_hi = ratio_bounds(1)
    assert PELL_LO < (2 * B_LO + 1) / ((1 + RATIO_HI) * beta_hi)
    assert (2 * B_HI + 1) / ((1 + RATIO_LO) * beta_lo) < PELL_HI


def rational_cutoff(num, den, c, p, q, d):
    """Euclidean expansion of one rational endpoint of the enclosure of alpha."""
    a_old, a, b_old, b = 1, 0, 0, 1
    partials, hits = [], []
    while den:
        k, rem = divmod(num, den)
        partials.append(k)
        a_old, a = a, k * a + a_old
        b_old, b = b, k * b + b_old
        scaled_square = c * p * a**2
        if scaled_square > PELL_HI:
            return partials, hits
        if scaled_square >= PELL_LO and a % 2 and b % 2:
            determinant = c * q * a**2 - (62 // c) * p * b**2
            if abs(determinant) == 16 and gcd(d, a * b) == 1:
                y = a * b * (p + q)
                if 2 * B_LO <= y - 1 <= 2 * B_HI:
                    hits.append({"P": p, "Q": q, "a0": a, "b0": b, "sign": determinant // 16})
        num, den = den, rem
    raise AssertionError("precision exhausted before the denominator cutoff")


def reference(minimum, maximum):
    rows = []
    for c in (1, 2, 31, 62):
        p_factor = c // 31 if c % 31 == 0 else 31 * c
        q_factor = 62 // p_factor
        row = {"c": c, "modular": 0, "primitive": 0, "cf_steps": 0, "hits": []}
        for u in range(((minimum + p_factor - 1) // p_factor) | 1, maximum // p_factor + 1, 2):
            p = p_factor * u
            q_min = RATIO_LO.numerator * p // RATIO_LO.denominator + 1
            q_max = (RATIO_HI.numerator * p - 1) // RATIO_HI.denominator
            for q in range(q_min, q_max + 1):
                v, surplus = divmod(q, q_factor)
                if surplus or v % 8 != u % 8:
                    continue
                row["modular"] += 1
                if gcd(p, q) != 1:
                    continue
                row["primitive"] += 1
                d = p * q // 62
                if isqrt(d)**2 == d:
                    continue
                lo = isqrt(d * PRECISION**2) * c
                hi = lo + c
                partials, hits = rational_cutoff(lo, p * PRECISION, c, p, q, d)
                assert (partials, hits) == rational_cutoff(hi, p * PRECISION, c, p, q, d)
                row["cf_steps"] += len(partials)
                row["hits"].extend(hits)
        rows.append(row)
    return rows


def execute(binary, minimum, maximum, *options):
    command = [str(binary.resolve()), "-min", str(minimum), "-max", str(maximum), *options]
    return json.loads(subprocess.run(command, check=True, capture_output=True, text=True).stdout)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--min", type=int, default=1)
    parser.add_argument("--max", type=int, default=1_000_000)
    args = parser.parse_args()
    check_constants()
    observed = execute(args.binary, args.min, args.max)
    expected = reference(args.min, args.max)
    for rows in (observed, expected):
        for row in rows:
            row["hits"].sort(key=lambda hit: (hit["P"], hit["Q"], hit["a0"]))
    assert observed == expected, (observed, expected)
    print(json.dumps(observed, indent=2))


if __name__ == "__main__":
    main()
