from fractions import Fraction as F
from math import gcd


def exp_bounds(x, terms=28):
    term = total = F(1)
    for n in range(1, terms + 1):
        term *= x / n
        total += term
    first_omitted = term * x / (terms + 1)
    tail_ratio = x / (terms + 2)
    assert tail_ratio < 1
    return total, total + first_omitted / (1 - tail_ratio)


def upper_difference(r, z, lower, upper):
    return 1 - (1 + F("2.5") * z / r + 2 * lower * (z / r) ** 2) / (
        r * (1 + F("2.5") * z + 2 * upper * z * z)
    )


def check() -> None:
    lower_frontier = F("31.4")
    z0 = 1 / lower_frontier
    assert exp_bounds(F("1.6"))[1] < 5
    assert exp_bounds(F("2.8"))[0] > 16
    assert exp_bounds(F("31.4"), 100)[1] < 46_000_250_000_000

    # The wide-band polynomial enclosure for the normalized Mandl slack.
    assert F("4.525") > F("4.375")
    assert F("1.025") > (
        F("20.375") * z0 + F("117.375") * z0**2
        + F("722.7") * z0**3 + 6601 * z0**4
    )

    theta_error = F(3, 5_000_000)
    initial_radius = F("0.525") * (lower_frontier / 30) ** 4 / 16
    theta_radius = 35**4 * F("3.01") * theta_error / 30
    analytic_radius = F("3.75") * 35**4 / 30**6
    assert F("0.75") + F("1.5") / 35 - initial_radius - theta_radius > F("0.66")
    assert (
        F("0.75") + F("1.5") / lower_frontier
        + initial_radius + theta_radius + analytic_radius < F("0.94")
    )

    # The sharper polynomial enclosure in the first logarithmic interval.
    assert -F("0.365") + F("20.555") / 35 > 0
    assert F("0.885") > (
        F("20.445") * z0 + F("117.175") * z0**2
        + F("720.87") * z0**3 + 6601 * z0**4
    )

    for left, ratio, low, high in (
        (lower_frontier, F("1.0551"), F("4.4"), F("5.5")),
        (F(33), F("1.0534"), F("3.5"), F(6)),
    ):
        log_upper = 2 * ((ratio - 1) * (left - F(1, 2)) + F(3, 4) / left - F(1, 8) / left**2)
        assert exp_bounds(log_upper)[0] > left
        result = upper_difference(ratio, 1 / left, low, high)
        assert result < F(1, 17)
        print(f"L >= {left}: outward upper difference {float(result):.12f}")
    assert F("1.0551") * 33 < 35

    coefficient_lower = (F("1.6") - 5 * z0) / (
        (1 + F("1.6") * z0) * (1 + F("2.5") * z0 + 7 * z0**2)
    )
    assert coefficient_lower > F(5, 4)
    assert z0 + F("2.5") * z0**2 + 12 * z0**3 < F(1, 25)

    # Sign of the crossed endpoint and rank product.
    polynomial_at_frontier = (
        F("0.075") - F("2.5075") * z0 + F("9.86875") * z0**2 + F("4.6064") * z0**3
    )
    derivative_upper = -F("2.5075") + F("19.7375") * z0 + F("13.8192") * z0**2
    assert polynomial_at_frontier > 0 > derivative_upper

    # The known triple has negative upper slack but obeys the exact identities.
    primes = (2, 3, 5, 7, 11)
    B, t, p = 9, 7, 11
    U, k = sum(q for q in primes if q <= B), sum(q <= B for q in primes)
    Y, i = sum(primes), len(primes)
    assert Y == t * (t + 1) // 2 == B * (B + 1) // 2 - U
    S0, S1 = B * k - 2 * U, p * i - 2 * Y
    R = F(S1 * U, S0 * Y)
    assert R == F(-17, 56)
    a, d = R.numerator, R.denominator
    G = gcd(U, S0)
    terminal_multiple = (2 * d * U + a * S0) // G
    assert terminal_multiple % p == 0
    assert d * (U // G) * p * i == terminal_multiple * Y
    assert d % (Y // gcd(Y, i * (U // G))) == 0

    # A genuine lower hit whose first prime prefix misses it by five.
    primes = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59)
    B, t, p = 34, 29, 59
    U, k = sum(q for q in primes if q <= B), sum(q <= B for q in primes)
    W, i = sum(primes), len(primes)
    Y = t * (t + 1) // 2
    assert Y == B * (B + 1) // 2 - U and W - p < Y < W
    S0 = B * k - 2 * U
    actual = F(U * (p * i - 2 * W), S0 * W)
    target = F(U * (p * i - 2 * Y), S0 * Y)
    assert W - Y == 5
    assert target - actual == F(U * p * i * (W - Y), S0 * W * Y)
    assert 1 <= (target - actual) * actual.denominator * target.denominator


if __name__ == "__main__":
    check()
