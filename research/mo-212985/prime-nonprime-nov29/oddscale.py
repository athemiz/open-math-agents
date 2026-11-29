"""Check rational prime-sum enclosures and enumerate odd 13-smooth scales."""

from bisect import bisect_left, bisect_right
from fractions import Fraction
from json import dumps
from math import factorial, isqrt


V = 5_405_400
BRANCHES = (
    (61_601, "88.2550183", "88.2550194", 6_920_057 * 10**27, 6_920_065 * 10**27),
    (61_951, "89.2549854", "89.2549866", 1_870_377 * 10**28, 1_870_381 * 10**28),
)
MINIMUM_B = (BRANCHES[0][0] - 1) // 2
MASSIAS_ROBIN_START = 70_841
AXLER_LOWER_START = 905_238_547
E_LOWER = Fraction(27, 10)
PSI_ERROR = Fraction(112, 10**11)
THETA_ERROR = Fraction(113, 10**11)
MASS_ERROR = Fraction(3, 10**11)
RATIO_CORRECTION = Fraction(1, 10**36)
LOG_INTEGRAL_TERMS = 8


def prime_sum(limit):
    prime = [True] * (limit + 1)
    prime[0] = prime[1] = False
    for p in range(2, isqrt(limit) + 1):
        if prime[p]:
            for multiple in range(p * p, limit + 1, p):
                prime[multiple] = False
    return sum(n for n, is_prime in enumerate(prime) if is_prime)


def ratio(k):
    return Fraction(4 * V, k**2)


def axler_bound(log_x, last_coefficient):
    z = 1 / Fraction(log_x)
    return z / 2 + z**2 / 4 + z**3 / 4 + last_coefficient * z**4 / 8


def integral_polynomial(log_x):
    return sum(
        Fraction(factorial(j), 2 ** (j + 1)) / log_x ** (j + 1)
        for j in range(LOG_INTEGRAL_TERMS)
    )


def exponential_bounds(x, terms=256):
    """Enclose exp(x) by a Taylor sum and a geometric bound for its tail."""
    assert 0 < x < terms + 2
    term = total = Fraction(1)
    for n in range(1, terms + 1):
        term *= x / n
        total += term
    first_omitted = term * x / (terms + 1)
    return total, total + first_omitted / (1 - x / (terms + 2))


def verify_common_bounds():
    assert sum(Fraction(1, factorial(j)) for j in range(5)) > E_LOWER
    max_ratio = ratio(BRANCHES[0][0]) * (1 + Fraction(1, 2 * MINIMUM_B)) ** 2
    min_ratio = ratio(BRANCHES[-1][0])
    initial_mass = prime_sum(MINIMUM_B)
    assert initial_mass > max_ratio * MASSIAS_ROBIN_START**2
    assert E_LOWER**21 > AXLER_LOWER_START and Fraction(1, 42) > max_ratio
    assert axler_bound(88, Fraction(12, 10)) > max_ratio
    assert axler_bound(90, Fraction(53, 10)) < min_ratio
    assert E_LOWER**88 > 10**37 and 0 < min_ratio <= max_ratio < 1
    assert Fraction(2, 10**37) < RATIO_CORRECTION

    assert PSI_ERROR + 60 / E_LOWER**30 < THETA_ERROR
    abel_error = 2 * THETA_ERROR / 88
    lower_tail = sum(
        Fraction(factorial(j), 88 ** (j + 1)) for j in range(LOG_INTEGRAL_TERMS)
    ) / E_LOWER**28
    upper_remainder = Fraction(
        factorial(LOG_INTEGRAL_TERMS), 2 ** (LOG_INTEGRAL_TERMS + 1) * 88**LOG_INTEGRAL_TERMS * 60
    )
    initial_contribution = 1 / E_LOWER**56
    assert abel_error + lower_tail < MASS_ERROR
    assert abel_error + upper_remainder + initial_contribution < MASS_ERROR
    return initial_mass


def verify_branch_bounds(k, log_low, log_high, scale_low, scale_high):
    low, high = Fraction(log_low), Fraction(log_high)
    assert 88 < low < high < 90
    assert integral_polynomial(low) - MASS_ERROR > ratio(k) + RATIO_CORRECTION
    assert integral_polynomial(high) + MASS_ERROR < ratio(k)
    exp_low, _ = exponential_bounds(low)
    _, exp_high = exponential_bounds(high)
    assert scale_low < (2 * exp_low + 1) / k
    assert (2 * exp_high + 1) / k < scale_high


def smooth_products(primes, limit):
    if not primes:
        yield 1
        return
    prime, *rest = primes
    power = 1
    while power <= limit:
        for tail in smooth_products(rest, limit // power):
            yield power * tail
        power *= prime


def check_scale_interval(pairs, triples, low, high):
    hits = []
    predecessor = 0
    successor = None
    for triple in triples:
        start = bisect_left(pairs, (low + triple - 1) // triple)
        stop = bisect_right(pairs, high // triple)
        hits.extend(pair * triple for pair in pairs[start:stop])
        if start:
            predecessor = max(predecessor, pairs[start - 1] * triple)
        if stop < len(pairs):
            upper = pairs[stop] * triple
            if successor is None or upper < successor:
                successor = upper
    return sorted(hits), predecessor, successor


def verify():
    initial_mass = verify_common_bounds()
    limit = 2 * max(row[-1] for row in BRANCHES)
    pairs = sorted(smooth_products((3, 5), limit))
    triples = tuple(smooth_products((7, 11, 13), limit))
    branches = []
    for k, log_low, log_high, scale_low, scale_high in BRANCHES:
        verify_branch_bounds(k, log_low, log_high, scale_low, scale_high)
        hits, predecessor, successor = check_scale_interval(pairs, triples, scale_low, scale_high)
        assert 0 < predecessor < scale_low < scale_high < successor < limit
        assert not hits, (k, hits)
        branches.append({
            "K": k,
            "log_B_interval": [log_low, log_high],
            "g_interval": [scale_low, scale_high],
            "odd_13_smooth_predecessor": predecessor,
            "odd_13_smooth_successor": successor,
            "survivors": hits,
        })
    return {
        "P_30800": initial_mass,
        "factor_group_limit": limit,
        "products_3_5": len(pairs),
        "products_7_11_13": len(triples),
        "branches": branches,
    }


if __name__ == "__main__":
    print(dumps(verify(), indent=2))
