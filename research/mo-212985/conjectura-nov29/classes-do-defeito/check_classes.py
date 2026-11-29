"""Verify the explicit constants and exact identities for the rank defects."""

from fractions import Fraction
from itertools import combinations
import json
from math import gcd, isqrt
from pathlib import Path


def exp_bounds(value, degree=140):
    term = total = Fraction(1)
    for index in range(1, degree + 1):
        term *= value / index
        total += term
    next_term = term * value / (degree + 1)
    return total, total + next_term / (1 - value / (degree + 2))


def check_constants():
    cut = 47_700_000_000_000
    certificate_path = (Path(__file__).resolve().parents[1]
                        / "cruzamentos-triangulares-primos" / "summary-2684.json")
    certificate = json.loads(certificate_path.read_text(encoding="utf-8-sig"))
    anchor = certificate["lower_rank_anchor"]
    assert anchor["cutoff"] == cut
    assert anchor["sum"] <= certificate["inclusive_value_bound"]
    assert 1 + Fraction(1, 31) + Fraction(23, 10 * 31**2) < Fraction(104, 100)
    assert exp_bounds(Fraction(31))[0] > 2500 * Fraction(25, 24) * 31**2
    assert exp_bounds(Fraction(31))[1] < cut < exp_bounds(Fraction(63, 2))[0]

    n_min = Fraction(233, 8)
    log_n_lower = Fraction("3.3714")
    log_n_upper = Fraction("3.372")
    assert exp_bounds(log_n_lower)[1] < n_min < exp_bounds(log_n_upper)[0]

    s_upper = Fraction("1.0104")
    f_upper = (s_upper + Fraction(1, 4)
               + (s_upper + Fraction(1, 2))**2 / (n_min - s_upper)
               - log_n_lower / 2)
    error_upper = (9 + Fraction(3, 10) * log_n_upper) / n_min
    assert f_upper < Fraction("-0.3441")
    assert error_upper < Fraction("0.34375")

    count = 48
    lhs = count**5 * Fraction(117, 4)**4
    rhs = 4 * Fraction(101, 100)**2 * Fraction(24, 25) * cut
    assert lhs < rhs
    print(f"Certified {count + 1} terms at the recorded frontier")


def check_model(i, j, d, expected):
    h = 2 * j * d - i**2
    assert h > Fraction(101, 100) * j**2 / 29**2
    assert 48**5 * 29**4 <= 4 * Fraction(101, 100)**2 * j
    pairs = []
    for r, s in combinations(range(49), 2):
        left, right = h + r*j, h + s*j
        product = left * right
        root = isqrt(product)
        if root**2 != product:
            continue
        q = left + right - 2*root
        gap = s - r
        assert q > 0 and (q * (q + 4*i**2)) % j == 0
        assert (gap*j)**2 == q * (4*h + 2*j*(r+s) - q)
        pairs.append((r, s, q))
    assert pairs == [expected]


if __name__ == "__main__":
    check_constants()
    a = 4_000_000
    check_model(a, 4*a*a + 1, a*a // 2, (0, 1, 1))
    assert gcd(2*a, 8*a*a + 1) == 1
    check_model(2*a, 8*a*a + 1, 2*a*a, (0, 2, 2))
    print("Model controls passed")
