"""Exclude the archived primitive directions by the joint prime moment."""

import argparse
import json
import sys
from collections import Counter
from fractions import Fraction as F
from math import factorial, floor, isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
DIRECTIONS = HERE.parent / "direcoes-do-encontro"
sys.path.insert(0, str(DIRECTIONS))
from check_log_windows import prime_count
from check_unit_increment import log_bounds

A = 2 * 10**12
C = F("0.024334")
ANCHOR = F(1, 10**6)
TINY = F(1, 10**17)
SCALE = 10**28
ORDER = 12
COUNT = tuple(F(factorial(m - 1)) for m in range(1, ORDER + 1))
MASS = tuple(coefficient / 2**m for m, coefficient in enumerate(COUNT, 1))
JOINT = tuple(a - b for a, b in zip(COUNT, MASS))
TAIL = factorial(ORDER)


def series(log_x, coefficients):
    value = F(0)
    for coefficient in reversed(coefficients):
        value = (value + coefficient) / log_x
    return value


def anchor_error():
    assert F(2718, 1000) < sum(F(1, factorial(j)) for j in range(7))
    assert F(2718, 1000)**40 > 10**17
    assert A / F(2718, 1000)**40 < F(1, 10**5)
    lo, hi = log_bounds(F(A))
    assert lo > 28
    count_lo = prime_count(1 / hi, False)
    count_hi = prime_count(1 / lo, True)
    mass_lo = series(hi, (F(1, 2), F(1, 4), F(1, 4), F(3, 20)))
    mass_hi = series(lo, (F(1, 2), F(1, 4), F(1, 4), F(53, 80)))
    count_error = max(count_hi - series(hi, COUNT), series(lo, COUNT) - count_lo)
    mass_error = max(mass_hi - series(hi, MASS), series(lo, MASS) - mass_lo)
    assert count_error + C / lo**4 < ANCHOR
    assert mass_error + C / lo**4 < ANCHOR


def count_error(log_x):
    return (ANCHOR * F(1, 10**5) * (40 / log_x)**4
            + C / (F(23, 28) * log_x**5)
            + TAIL / (F(15, 28) * log_x**13))


def mass_error(log_x):
    return (ANCHOR * F(1, 10**10) * (40 / log_x)**4
            + C / (F(52, 28) * log_x**4)
            + F(TAIL, 2**ORDER) / (F(43, 28) * log_x**13))


def mass(lo, hi):
    error = C / lo**4 + mass_error(lo)
    return series(hi, MASS) - error, series(lo, MASS) + error


def moment(lo, hi):
    error = count_error(lo) + mass_error(lo)
    return series(hi, JOINT) - error, series(lo, JOINT) + error


def sqrt_lo(x):
    return F(isqrt(floor(x * SCALE**2)), SCALE)


def sqrt_hi(x):
    return sqrt_lo(x) + F(1, SCALE)


def square(lo, hi):
    assert lo <= hi
    minimum = 0 if lo <= 0 <= hi else min(lo**2, hi**2)
    return minimum, max(lo**2, hi**2)


def separation(left, right):
    return max(left[0] - right[1], right[0] - left[1])


def cell(lo, hi, rho, kappa):
    assert 40 <= lo < hi < 85
    mass_lo, mass_hi = mass(lo, hi)
    assert 0 < mass_lo <= mass_hi < F(1, 4)
    triangular_lo = 1 - 2 * mass_hi
    triangular_hi = 1 + TINY - 2 * mass_lo
    alpha_lo = sqrt_lo(triangular_lo) - TINY
    alpha_hi = sqrt_hi(triangular_hi + TINY**2 / 4)
    square_lo, square_hi = square(alpha_lo - (1 - rho), alpha_hi - (1 - rho))
    center = rho - rho**2 / 2
    required = center + square_lo / 2 - 10 * TINY, center + square_hi / 2 + 10 * TINY
    margin = separation(moment(lo, hi), required)
    if margin > 0:
        return "B", margin

    # P(B)<C(B), and the mass bound at 10B gives P(10B)>C(B).
    q_lo, q_hi = F(1), F(10)
    assert log_bounds(q_hi)[1] < 3
    assert mass(hi, hi + 3)[0] * 200 > 1 + TINY
    for _ in range(8):
        p_lo = lo + log_bounds(q_lo)[0]
        p_hi = hi + log_bounds(q_hi)[1]
        p_mass_lo, p_mass_hi = mass(p_lo, p_hi)
        q_lo = max(q_lo, sqrt_lo(triangular_lo / (2 * p_mass_hi)))
        q_hi = min(q_hi, sqrt_hi(triangular_hi / (2 * p_mass_lo)))
        assert q_lo <= q_hi
    p_lo = lo + log_bounds(q_lo)[0]
    p_hi = hi + log_bounds(q_hi)[1]
    p_mass_lo, p_mass_hi = mass(p_lo, p_hi)
    u_lo = sqrt_lo(2 * p_mass_lo) - TINY
    u_hi = sqrt_hi(2 * p_mass_hi + TINY**2 / 4)
    square_lo, square_hi = square(u_lo - kappa, u_hi - kappa)
    center = kappa**2 / 2
    required = center - square_hi / 2 - 13 * TINY, center - square_lo / 2 + 13 * TINY
    margin = separation(moment(p_lo, p_hi), required)
    if margin > 0:
        return "p", margin
    return None, F(0)


def calculate():
    anchor_error()
    source = json.loads((DIRECTIONS / "first-ten.json").read_text(encoding="utf8"))
    assert source["log_band"] == [31, 120] and source["maximum_n"] == 10
    ticks = source["ticks_per_unit"]
    assert ticks == 10**7
    records = []
    for row in source["directions"]:
        n, k, w = (row[key] for key in ("n", "k", "w"))
        rho, kappa = F(n, w), F(k, w)
        assert 0 < rho < 1 and 0 < kappa < 1
        for ix, end in row["interval_ticks"]:
            counts = Counter()
            leaves = []

            def visit(lo, hi, path):
                cut, margin = cell(lo, hi, rho, kappa)
                if cut:
                    counts[cut] += 1
                    leaves.append({"dyadic_path": path, "cut": cut,
                                   "margin_floor_scaled_by_1e17": floor(margin * 10**17)})
                    return
                assert len(path) < 24, (row, lo, hi)
                midpoint = (lo + hi) / 2
                visit(lo, midpoint, path + "0")
                visit(midpoint, hi, path + "1")

            visit(F(ix, ticks), F(end, ticks), "")
            records.append({"direction": [n, k, w], "interval_ticks": [ix, end],
                            "cells_at_B": counts["B"], "cells_at_p": counts["p"],
                            "leaves": leaves})
    assert [row["direction"] for row in records] == [[7, 85, 544], [10, 179, 1650]]
    return {"ticks_per_unit": ticks, "directions": records}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    options = parser.parse_args()
    result = calculate()
    output = HERE / "joint-moment.json"
    if options.write:
        output.write_text(json.dumps(result, indent=2) + "\n", encoding="utf8")
    else:
        assert json.loads(output.read_text(encoding="utf8")) == result
    print(json.dumps(result, indent=2))
