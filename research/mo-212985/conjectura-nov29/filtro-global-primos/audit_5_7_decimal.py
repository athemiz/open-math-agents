"""Independently replay the finite 5/7 exclusion using Decimal logarithms."""

from decimal import Decimal, localcontext
from fractions import Fraction
from hashlib import sha256
from math import isqrt


def log_enclosure(linear, radical):
    places = 2150
    scale = 10**places
    lower = linear * scale + isqrt(radical * scale**2)
    with localcontext() as context:
        context.prec = places + 12
        unit_low = Decimal(lower).scaleb(-places)
        unit_high = Decimal(lower + 1).scaleb(-places)
        # Decimal.ln is correctly rounded. Adjacent Decimal values bound each true ln.
        return (Fraction(unit_low.ln().next_minus()),
                Fraction(unit_high.ln().next_plus()))


def certified_convergents(lower, upper):
    lo_num, lo_den = lower.numerator, lower.denominator
    hi_num, hi_den = upper.numerator, upper.denominator
    p0, p1 = 0, 1
    q0, q1 = 1, 0
    while True:
        lo_coeff, lo_rem = divmod(lo_num, lo_den)
        hi_coeff, hi_rem = divmod(hi_num, hi_den)
        assert lo_coeff == hi_coeff and 0 < lo_rem and 0 < hi_rem
        p0, p1 = p1, lo_coeff * p1 + p0
        q0, q1 = q1, lo_coeff * q1 + q0
        yield lo_coeff, p1, q1
        lo_num, lo_den, hi_num, hi_den = hi_den, hi_rem, lo_den, lo_rem


def check():
    limit = 10**1000
    large_low, large_high = log_enclosure(19, 360)
    small_low, small_high = log_enclosure(15, 224)
    center_low, center_high = 1 / (2 * large_high), 1 / (2 * large_low)
    assert Fraction(18, 5) < large_low < large_high < Fraction(15, 4)
    assert 3 < small_low < small_high
    coefficients, candidates = [], []
    lower_count = 0
    for coefficient, p, q in certified_convergents(large_low / small_high, large_high / small_low):
        coefficients.append(coefficient)
        if q > limit:
            break
        low = q * (q * large_low - p * small_high)
        high = q * (q * large_high - p * small_low)
        if high < 0:
            continue
        assert 0 < low <= high
        lower_count += 1
        # The interval for g² is strictly between these rational endpoints.
        excluded_below = 1 / (8 * high)
        excluded_above = 1 / (6 * low)
        left = isqrt(excluded_below.numerator // excluded_below.denominator) + 1
        right = isqrt((excluded_above.numerator - 1) // excluded_above.denominator)
        left = max(left, 1 + 9 // q)
        right = min(right, limit // q)
        for g in range(left, right + 1):
            n = g * q
            assert n * max(center_low - g*g*high, g*g*low - center_high) >= 1
            candidates.append((n, g * p))
    digest = sha256(','.join(map(str, coefficients)).encode('ascii')).hexdigest()
    assert len(coefficients) == 1974 and lower_count == 987 and len(candidates) == 28
    assert len(str(min(n for n, _ in candidates))) == 106
    assert digest == 'f7078c5b495c95bbe0e5dcdf8956302ac38259485efd4764066ddc81b6486c8a'
    print(f'{len(coefficients)} coefficients, {lower_count} lower convergents, {len(candidates)} exclusions')
    print(digest)


if __name__ == '__main__':
    check()
