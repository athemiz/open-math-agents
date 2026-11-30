"""Exact rational bounds for the two normalized real elliptic logarithms."""

from argparse import ArgumentParser
from fractions import Fraction
from math import isqrt


GENERATORS = {9: (-16, 14), 10: (-18, 16)}


def double_generator(k):
    """Double the specified point on y²=(x+2k)(x+k)(x+2)."""
    x, y = map(Fraction, GENERATORS[k])
    a2 = 3*k + 2
    a4 = 2*k*k + 6*k
    slope = (3*x*x + 2*a2*x + a4)/(2*y)
    x2 = slope*slope - a2 - 2*x
    y2 = slope*(x-x2) - y
    assert y*y == (x+2*k)*(x+k)*(x+2)
    assert y2*y2 == (x2+2*k)*(x2+k)*(x2+2)
    return x2, y2


def atan_bounds(base, tolerance):
    """Bound arctan(1/base) by consecutive alternating partial sums."""
    x = Fraction(1, base)
    x_squared = x*x
    total = Fraction(0)
    power = x
    n = 0
    while power/(2*n+1) > tolerance:
        total += (-1)**n * power/(2*n+1)
        power *= x_squared
        n += 1
    consecutive = total + (-1)**n * power/(2*n+1)
    return min(total, consecutive), max(total, consecutive)


def pi_bounds(tolerance):
    a_lower, a_upper = atan_bounds(5, tolerance)
    b_lower, b_upper = atan_bounds(239, tolerance)
    return 16*a_lower - 4*b_upper, 16*a_upper - 4*b_lower


def sqrt_bounds(value, scale):
    """Bound sqrt(value) with outward-rounded fractions of denominator scale."""
    numerator = value.numerator*scale*scale
    denominator = value.denominator
    root = isqrt(numerator//denominator)
    lower = Fraction(root, scale)
    upper = Fraction(root+1, scale)
    assert lower*lower <= value < upper*upper
    return lower, upper


def complete_series(m, tolerance):
    """Bound 2K(m)/pi using coefficients bounded by one."""
    n = 0
    power = Fraction(1)
    a = Fraction(1)
    total = Fraction(0)
    while power > tolerance*(1-m):
        total += a*a*power
        a *= Fraction(2*n+1, 2*n+2)
        power *= m
        n += 1
    return total, total+power/(1-m)


def incomplete_series(v, m, tolerance):
    """Bound F(arcsin(sqrt(v))|m)/sqrt(v) using a power-series recurrence."""
    n = 0
    power = Fraction(1)
    previous, c = Fraction(0), Fraction(1)
    total = Fraction(0)
    while power > tolerance*(1-v):
        assert 0 <= c <= 1
        total += c*power/(2*n+1)
        previous, c = c, ((1+m)*(2*n+1)*c-2*m*n*previous)/(2*n+2)
        power *= v
        n += 1
    return total, total+power/((2*n+1)*(1-v))


def certified_interval(k, digits=270):
    """Return (lo, hi, scale), enclosing the positive choice of alpha_k."""
    if digits < 1:
        raise ValueError("digits must be positive")
    x2, _ = double_generator(k)
    v = Fraction(2*k-2)/(x2+2*k)
    m = Fraction(k, 2*k-2)
    assert 0 < v < 1 and 0 < m < 1
    work_scale = 10**(digits+20)
    tolerance = Fraction(1, work_scale)
    numerator_lower, numerator_upper = incomplete_series(v, m, tolerance)
    denominator_lower, denominator_upper = complete_series(m, tolerance)
    pi_lower, pi_upper = pi_bounds(tolerance)
    root_lower, root_upper = sqrt_bounds(v, work_scale)
    lower = root_lower*numerator_lower/(pi_upper*denominator_upper)
    upper = root_upper*numerator_upper/(pi_lower*denominator_lower)
    scale = 10**digits
    assert 0 < lower < upper < Fraction(1, 2)
    assert upper-lower < Fraction(1, scale)
    lo = lower.numerator*scale//lower.denominator
    hi = -((-upper.numerator*scale)//upper.denominator)
    assert Fraction(lo, scale) <= lower < upper <= Fraction(hi, scale)
    assert 1 <= hi-lo <= 2
    return lo, hi, scale


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--digits", type=int, default=270)
    args = parser.parse_args()
    for k in GENERATORS:
        lo, hi, scale = certified_interval(k, args.digits)
        print(f"{k}: ({lo}, {hi}, {scale})")
        print(f"   [0.{lo:0{args.digits}d}, 0.{hi:0{args.digits}d}]")


if __name__ == "__main__":
    main()
