"""Exclude large free indices using certified intervals for two real elliptic logarithms."""

from fractions import Fraction
from intervalos_reais import certified_interval


def convergents_shared_by_interval(lo, hi, limit):
    previous_num, numerator = 0, 1
    previous_den, denominator = 1, 0
    known = None
    while True:
        partial = lo.numerator // lo.denominator
        assert partial == hi.numerator // hi.denominator, "increase certified precision"
        new_num = partial * numerator + previous_num
        new_den = partial * denominator + previous_den
        if known is not None:
            yield known[0], known[1], new_den
        if new_den > limit:
            return
        previous_num, numerator = numerator, new_num
        previous_den, denominator = denominator, new_den
        known = (new_num, new_den)
        lo, hi = 1 / (hi - partial), 1 / (lo - partial)


def verify(k, limit):
    lower, upper, scale = certified_interval(k)
    lo, hi = Fraction(lower, scale), Fraction(upper, scale)
    count = tested = 0
    for p, q, next_q in convergents_shared_by_interval(lo, hi, limit):
        count += 1
        multiple = max(1, (200 + q - 1) // q)
        # |q*alpha - p| > 1/(q + next_q) for a convergent.
        while multiple * q <= limit and multiple**3 * q**2 < 9 * (q + next_q):
            left, right = q * lower - p * scale, q * upper - p * scale
            assert left * right > 0
            min_error = min(abs(left), abs(right))
            assert multiple**3 * q**2 * min_error >= 9 * scale, (k, multiple*q)
            tested += 1
            multiple += 1
    print(f"k={k}: {count} convergents, {tested} large-denominator multiples needed the certified interval")


if __name__ == "__main__":
    for curve in (9, 10):
        verify(curve, 10**130)
