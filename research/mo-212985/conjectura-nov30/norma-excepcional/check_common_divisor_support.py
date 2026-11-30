#!/usr/bin/env python3
"""Verify the divisor exclusion once the analytic rho interval is certified."""

from fractions import Fraction
from math import gcd

from check_exceptional_norm import RHO_HI, RHO_LO


RATIO_LO = Fraction("257.77777468960")
RATIO_HI = Fraction("257.77777652965")
MASS_CORRECTION = Fraction("1e-20")
COFACTOR_LIMIT = 1159


def rho_at_ratio(ratio):
    return (ratio - 1) ** 2 / (4 * ratio)


def check():
    assert 1 < RATIO_LO < RATIO_HI < Fraction(2320, 9)
    assert rho_at_ratio(RATIO_LO) < RHO_LO - MASS_CORRECTION
    assert rho_at_ratio(RATIO_HI) > RHO_HI + MASS_CORRECTION

    label_slope = 2320 - 9 * RATIO_LO
    smaller_factor_min = int(1 / label_slope) + 1
    assert smaller_factor_min == 35980
    mass_min = RATIO_LO * smaller_factor_min**2 / 62
    assert mass_min > 5_380_000_000 and mass_min > 73_364**2

    assert RATIO_LO * smaller_factor_min > 62 * COFACTOR_LIMIT
    assert smaller_factor_min > 31 * COFACTOR_LIMIT
    base_min = (smaller_factor_min + 61) // 62
    assert 2 * base_min > COFACTOR_LIMIT
    assert label_slope * 62 * COFACTOR_LIMIT < 2

    expected = {
        599: (3, 1),
        671: (43, 1),
        743: (19, 1),
        815: (3, 2),
        887: (787, 1),
        959: (641, 1),
        1031: (3, 1),
        1103: (11, 1),
    }
    bases = [base for base in range(base_min, COFACTOR_LIMIT + 1) if base % 72 == 23]
    assert bases == list(expected)
    for base in bases:
        factor, remainder = divmod(143840 * base - 1, 9)
        assert remainder == 0 and base * factor % 8 == 1
        divisor, exponent = expected[base]
        quotient, remainder = divmod(factor, divisor**exponent)
        assert remainder == 0 and quotient > 1 and gcd(quotient, divisor) == 1
        print(f"{base}: {factor} = {divisor}^{exponent} * {quotient}")


if __name__ == "__main__":
    check()
