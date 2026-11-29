"""Compare norm-orbit enumeration with the unimodular search and audit mass enclosures."""

import argparse
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction
from functools import lru_cache
from math import ceil, floor, gcd, isqrt
from pathlib import Path
import json

import neighbor_pell


HERE = Path(__file__).resolve().parent
FRONTIER = 36_200_000_000_000
VERIFIED_VALUE = 633_885_438_327_708_999_026_813_890


def load_orbits(path):
    rows = []
    summary = None
    for line in path.read_text(encoding="utf-8-sig").splitlines():
        tag, *values = line.strip().split(",")
        numbers = tuple(map(int, values))
        if tag == "M":
            gap, s, position, r, J, K, b = numbers
            assert 2 <= gap <= 1600 and gap % 2 == 0
            assert s in (1, 2, 4, 8) and position in (-1, 0, 1)
            assert r > s and gcd(r, s) == 1 and J > FRONTIER
            d = (K**2 - s**2) // b**2
            assert K**2 - d*b**2 == s**2 and d > 0
            assert all(d % (a*a) for a in range(2, isqrt(d)+1))
            assert isqrt(gap*d)**2 == gap*d and gap % d == 0
            lo = max(s + 1, floor(Fraction(2*s*2**floor(Fraction(1000*gap, 2776)), gap)))
            hi = ceil(Fraction(3*s*2**ceil(Fraction(1000*(gap+5), 2772)), gap))
            assert lo <= r <= hi
            if position == 0:
                assert K == r and s*J == 2*isqrt(gap*d)*b
            else:
                assert K == 2*r + position*s and s*J == isqrt(gap*d)*b
            rows.append((gap, s, position, r, J))
        else:
            assert tag == "S" and summary is None
            summary = numbers
    assert summary is not None and summary[0] == 1600 and summary[-1] == len(rows)
    assert len(rows) == len(set(rows))
    return sorted(rows), summary


@lru_cache(maxsize=32768)
def independent_prime_bounds(x):
    assert x >= 905_238_547
    with localcontext() as context:
        context.prec = 100
        logarithm = Decimal(x).ln()
        log_lo = Fraction(logarithm.next_minus())
        log_hi = Fraction(logarithm.next_plus())
    estimate = lambda z, a: x*x * sum(
        coefficient / z**(degree+1)
        for degree, coefficient in enumerate((Fraction(1, 2), Fraction(1, 4), Fraction(1, 4), a))
    )
    return floor(estimate(log_hi, Fraction(3, 20)))+1, ceil(estimate(log_lo, Fraction(53, 80)))-1


def h_range(J, bottom, top):
    return bottom + ((1-J-bottom) % 2), top - ((top+J-1) % 2)


def mass_triangular(n):
    return n*(n+1)//2


def verify_one(gap, s, position, r, J):
    bottom, top = h_range(J, max(1, 2*(FRONTIER+1)-J+1), J//10+1)
    if bottom > top:
        return ("below_lower_frontier", 0)
    for _ in range(14):
        if bottom > top:
            return ("lower_mass", 0)
        lo_mass = independent_prime_bounds((J+bottom-1)//2)[0]
        hi_mass = independent_prime_bounds((J+top-1)//2)[1]
        narrower = h_range(J, max(bottom, ceil(Fraction(2*lo_mass, J))),
                           min(top, floor(Fraction(2*hi_mass, J))))
        if narrower == (bottom, top):
            break
        bottom, top = narrower
    if bottom > top:
        return ("lower_mass", 0)

    def middle_prime(h):
        return Fraction(gap*(r-s), 2*s) - Fraction(s*h*h, 8*(r-position*s))

    p_low = ceil(middle_prime(top))
    p_high = floor(middle_prime(bottom))
    if p_low > p_high:
        return ("no_integral_upper_prime", 0)
    if p_high <= 5*FRONTIER:
        direct_upper = independent_prime_bounds(p_high + (gap if position == 1 else 0))[1]
        assert direct_upper <= VERIFIED_VALUE
        return ("below_upper_frontier", VERIFIED_VALUE-direct_upper)

    lo_mass = independent_prime_bounds(p_low)[0]
    hi_mass = independent_prime_bounds(p_high)[1]
    if position < 0:
        lo_mass, hi_mass = lo_mass-p_high, hi_mass-p_low
    if position > 0:
        lo_mass, hi_mass = lo_mass+p_low+gap, hi_mass+p_high+gap
    lo_target = mass_triangular((J-top-1)//2)
    hi_target = mass_triangular((J-bottom-1)//2)
    if lo_mass > hi_target:
        return ("upper_mass_above", lo_mass-hi_target)
    if hi_mass < lo_target:
        return ("upper_mass_below", lo_target-hi_mass)
    raise ArithmeticError(f"overlap remains at {(gap, s, position, r, J)}")


def run(input_path):
    independent_rows, summary = load_orbits(input_path)
    production_rows = [
        (gap, s, position, r, J)
        for gap in range(2, 1601, 2)
        for s in (1, 2, 4, 8)
        for position in (-1, 0, 1)
        for r, J in neighbor_pell.options(gap, s, position)
    ]
    assert independent_rows == sorted(production_rows)
    counts = Counter()
    counts_by_position = {str(position): Counter() for position in (-1, 0, 1)}
    margins = {}
    below = []
    for model in independent_rows:
        side, margin = verify_one(*model)
        counts[side] += 1
        counts_by_position[str(model[2])][side] += 1
        if margin:
            margins[side] = min(margins.get(side, margin), margin)
        if side in ("below_lower_frontier", "below_upper_frontier"):
            below.append(model)
    return {
        "cap": summary[0],
        "certified_fields": summary[1],
        "norm_equations": summary[2],
        "orbits_with_checked_endpoints": summary[3],
        "exact_exp_endpoint_checks": summary[4],
        "models_identical": summary[5],
        "independent_classifications": counts,
        "independent_classifications_by_position": counts_by_position,
        "minimum_positive_margins": margins,
        "models_below_verified_range": below,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--orbits", type=Path, default=HERE / "audit_orbits.csv")
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    output = json.dumps(run(args.orbits), indent=2) + "\n"
    if args.out:
        args.out.write_text(output, encoding="utf-8", newline="\n")
    print(output, end="")
