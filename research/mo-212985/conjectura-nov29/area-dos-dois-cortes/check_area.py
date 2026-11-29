"""Check the rational margins and two small prime-gap area controls."""

from fractions import Fraction as F
from math import isqrt


L0 = F(157, 5)
z0 = 1 / L0


def exponential_interval(x, degree=32):
    term = total = F(1)
    for n in range(1, degree + 1):
        term *= x / n
        total += term
    tail = term * x / (degree + 1) / (1 - x / (degree + 2))
    return total, total + tail


def polynomial_sum(*polynomials):
    result = [F(0)] * max(map(len, polynomials))
    for polynomial in polynomials:
        for j, coeff in enumerate(polynomial):
            result[j] += coeff
    return result


def polynomial_product(left, right):
    result = [F(0)] * (len(left) + len(right) - 1)
    for j, coeff in enumerate(left):
        for k, other in enumerate(right):
            result[j + k] += coeff * other
    return result


def check_pi_product():
    assert exponential_interval(F(10, 3))[1] < F("0.97") ** 2 * L0
    assert L0**5 / 40320 > 100  # e^L > L^8/8!, and hence B > 100 L^3.
    assert F(3, 40) > F(2, 100)
    assert F(1, 4) - z0 - F("1.575") * z0**2 > 0
    assert 1 - z0 / 2 - z0**2 / 2 - z0**3 / 200 > F("0.98")
    assert F(1, 2) + z0 / 2 + z0**2 / 200 < F("0.52")

    m = [1, F(5, 3)]
    m2 = polynomial_product(m, m)
    m3 = polynomial_product(m2, m)
    upper_mu_numerator = polynomial_sum(
        m3,
        polynomial_product([0, F(1, 2)], m2),
        polynomial_product([0, 0, F(5, 4)], m),
        [0, 0, 0, 6],
    )
    difference = polynomial_sum(
        polynomial_product([1, 0, -F(1, 7)], m3),
        polynomial_product([-1, F(1, 2), F(3, 8), F(2, 5)], upper_mu_numerator),
    )
    assert difference[:2] == [0, 0]
    coefficients = difference[2:]
    assert all(c > 0 for c in coefficients[2:])
    endpoint = sum(c * z0**j for j, c in enumerate(coefficients))
    derivative_upper = sum(j * c * z0 ** (j - 1) for j, c in enumerate(coefficients) if j > 0)
    assert endpoint > 0 > derivative_upper
    assert F("0.98") / 7 > F("0.52")**2 / 2
    print("Normalized endpoint polynomial margin:", endpoint)


def check_area_upper():
    assert exponential_interval(F("3.3"))[1] < L0 < exponential_interval(F("3.45"))[0]
    # At L0, the inequality delta - log(L)/2 < 1/100 has ample margin.
    assert (
        F("3.45") / 4 - L0 / 100 - F("0.745") + F(1, 8) / L0 < 0
    )
    assert F(1, 4) / L0 < F(1, 100)
    # Derivative numerators of the decreasing first two positive terms.
    assert F("1.47") + F("0.8") / L0 < F("3.3") / 2
    assert F("7.6") + 2 / L0 < F("2.5") * F("3.3")

    delta_bound = F("3.45") / 2 + F("0.01")
    span = L0 + F("1.6")
    high = (
        (delta_bound - F("0.98")) / span
        + (F("2.5") * (delta_bound + F("1.52")) - 7) / span**2
        + 7 * (delta_bound + F("1.52")) / span**3
    )
    assert high < F(1, 40)
    assert (
        F("1.25") * F("3.45") / L0
        + (F("3.5") * F("3.45") + F("10.71")) / L0**2
        < F("0.97")
    )
    assert F(78, 79) ** 2 < F(39, 40)
    assert 1 - F(2468, 2469) ** 2 > 1 / (40 * (L0 - F("0.52")))
    print("Upper normalized area margin:", high)


def check_controls():
    primes = [n for n in range(2, 60) if all(n % q for q in range(2, isqrt(n) + 1))]
    for B, t, p, expected in ((9, 7, 11, 0), (34, 29, 59, 5)):
        upper = [q for q in primes if q <= p]
        i, U, W = len(upper), sum(q for q in primes if q <= B), sum(upper)
        T = lambda n: n * (n + 1) // 2
        Y, h = T(t), B - t
        assert Y == T(B) - U and W - p < Y <= W
        area = sum(p - q for q in upper)
        assert area == p * i - W
        assert area == sum(j * (b - a) for j, (a, b) in enumerate(zip(upper, upper[1:]), 1))
        assert area == sum(sum(q <= n for q in upper) for n in range(1, p))
        deficit = T(B) - area
        K = B * t - p * i
        S = p * i - 2 * W
        assert deficit - (T(h) + t + K) == W - Y == U - S - deficit == expected


if __name__ == "__main__":
    check_pi_product()
    check_area_upper()
    check_controls()
