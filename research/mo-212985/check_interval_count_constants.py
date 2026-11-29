"""Exact arithmetic for the effective interval-length bound."""

from fractions import Fraction as F
from math import factorial


def main():
    # e lies between the sum through 1/6! and that sum plus a geometric tail.
    lo = sum(F(1, factorial(i)) for i in range(7))
    hi = lo + F(8, 7 * factorial(7))
    base = 201 * 10**12
    assert hi**31 < 36 * 10**12 and hi**32 < base < lo**33
    assert F(11, 2) < lo**2
    assert F(29, 30) * (32 - F(52, 100)) > F(121, 4) * (1 + F(1, base))
    assert 1 + F(1, 31) + F(2334, 1000 * 31**2) < F(26, 25)
    assert 1 - F(26, 25) * F(2, 11) * F(16, 15) > F(399, 500)
    m_lower = base * (F(399, 500 * 33) + F(1, 33**2))
    assert m_lower > 5 * 10**12
    print("Lower bound from the displayed rational estimates:", m_lower)


if __name__ == "__main__":
    main()
