"""Certify lower coincidences for squarefree parts 5 and 7."""

from argparse import ArgumentParser
from fractions import Fraction
from hashlib import sha256
from math import isqrt


def ceil_div(numerator, denominator):
    return -(-numerator // denominator)


def logarithm_bounds(u_low, u_high, scale, terms):
    """Bound scale * log((1 + u) / (1 - u)) for scaled bounds on u."""
    assert 0 <= u_low <= u_high <= scale // 2
    square_low = u_low**2 // scale
    square_high = ceil_div(u_high**2, scale)
    power_low, power_high = u_low, u_high
    log_low, log_high = 0, 0
    for odd in range(1, 2 * terms, 2):
        log_low += 2 * power_low // odd
        log_high += ceil_div(2 * power_high, odd)
        power_low = power_low * square_low // scale
        power_high = ceil_div(power_high * square_high, scale)
        if power_high <= 1:
            break
    return log_low, log_high + 3 * power_high


def logarithm_of_unit(integer_part, radical, exponent_of_two, scale, terms, log_two):
    radical_low = isqrt(radical * scale**2)
    unit_low = integer_part * scale + radical_low
    unit_high = unit_low + 1
    two_power = 2**exponent_of_two * scale
    u_low = scale * (unit_low - two_power) // (unit_low + two_power)
    u_high = ceil_div(scale * (unit_high - two_power), unit_high + two_power)
    log_low, log_high = logarithm_bounds(u_low, u_high, scale, terms)
    return log_low + exponent_of_two * log_two[0], log_high + exponent_of_two * log_two[1]


def convergents(xi_low, xi_high, limit):
    """Yield a certified continued-fraction prefix, including its first q > limit."""
    p_prev, q_prev, p, q = 0, 1, 1, 0
    index = 0
    while True:
        coefficient = xi_low.numerator // xi_low.denominator
        assert coefficient == xi_high.numerator // xi_high.denominator
        p_prev, p = p, coefficient * p + p_prev
        q_prev, q = q, coefficient * q + q_prev
        yield index, p, q, coefficient
        if q > limit:
            return
        assert xi_low > coefficient
        xi_low, xi_high = 1 / (xi_high - coefficient), 1 / (xi_low - coefficient)
        index += 1


def triangle(index):
    return index * (index + 1) // 2


def pell_indices(x, y, radicand, count):
    center, second = 1, 0
    for _ in range(count):
        center, second = x * center + radicand * y * second, y * center + x * second
        yield (center - 1) // 2


def primes_through(limit):
    candidates = [True] * (limit + 1)
    candidates[0] = candidates[1] = False
    for prime in range(2, isqrt(limit) + 1):
        if candidates[prime]:
            for multiple in range(prime * prime, limit + 1, prime):
                candidates[multiple] = False
    return [value for value in range(2, limit + 1) if candidates[value]]


def check_small_indices():
    # Check that the supplied positive Pell solutions are fundamental.
    for radix, x, y in [(40, 19, 3), (56, 15, 2)]:
        assert x**2 - radix * y**2 == 1
        assert all(isqrt(1 + radix * z**2)**2 != 1 + radix * z**2 for z in range(1, y))
    small_cutoffs = list(pell_indices(19, 3, 40, 10))
    t_values = list(pell_indices(15, 2, 56, 12))
    assert t_values[-1] > small_cutoffs[-1]
    assert small_cutoffs[-1] == 1_558_709_801_289_000
    assert small_cutoffs[-1] > 905_238_547
    primes = primes_through(360)
    hits = []
    for index, cutoff in enumerate(small_cutoffs[:-1], 1):
        target = max(t for t in t_values if t < cutoff)
        if cutoff <= 360:
            lower = triangle(cutoff) - sum(p for p in primes if p <= cutoff)
            if triangle(target) == lower:
                hits.append((index, cutoff, target, lower))
                assert cutoff not in primes
                assert sum(p for p in primes if p <= 11) == lower
            else:
                assert triangle(target) < lower
        else:
            assert triangle(target) < triangle(cutoff // 2)
    assert hits == [(1, 9, 7, 28)]
    return hits


def check_large_indices(digits):
    limit = 10**digits
    precision = 2 * digits + 100
    scale = 10**precision
    terms = ceil_div(11 * precision, 10)
    log_two = logarithm_bounds(scale // 3, ceil_div(scale, 3), scale, terms)
    big_a_low, big_a_high = logarithm_of_unit(19, 360, 5, scale, terms, log_two)
    a_low, a_high = logarithm_of_unit(15, 224, 4, scale, terms, log_two)
    assert 18 * scale < 5 * big_a_low < 5 * big_a_high
    assert 4 * big_a_high < 15 * scale
    assert a_low > 3 * scale
    assert 4 * log_two[1] < 3 * scale
    center_low = scale**2 // (2 * big_a_high)
    center_high = ceil_div(scale**2, 2 * big_a_low)
    lower = Fraction(big_a_low, a_high)
    upper = Fraction(big_a_high, a_low)
    coefficients = []
    checked_lower_convergents = 0
    wide_candidates = 0
    first_candidate_digits = None

    for index, p, q, coeff in convergents(lower, upper, limit):
        coefficients.append(coeff)
        if q > limit:
            break
        if index % 2:
            continue
        checked_lower_convergents += 1
        quality_low = q * (q * big_a_low - p * a_high)
        quality_high = q * (q * big_a_high - p * a_low)
        assert 0 < quality_low <= quality_high

        first_g = max(ceil_div(10, q), isqrt(scale // (8 * quality_high)) + 1)
        last_g = min(limit // q, isqrt((scale - 1) // (6 * quality_low)))
        for g in range(first_g, last_g + 1):
            n = g * q
            wide_candidates += 1
            if first_candidate_digits is None:
                first_candidate_digits = len(str(n))
            low_gap = center_low - g**2 * quality_high
            high_gap = g**2 * quality_low - center_high
            assert n * max(low_gap, high_gap) >= scale, (index, p, q, g)

    assert q > limit
    record_hash = sha256(",".join(map(str, coefficients)).encode("ascii")).hexdigest()
    return len(coefficients), checked_lower_convergents, wide_candidates, first_candidate_digits, record_hash


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--digits", type=int, default=1000, help="verify Pell exponents n <= 10**digits")
    args = parser.parse_args()
    assert args.digits >= 1
    print("Small exact hits (exponent, B, t, value):", check_small_indices(), flush=True)
    coeffs, lower, candidates, first_size, sha = check_large_indices(args.digits)
    print(f"Certified coefficients including the stopping coefficient: {coeffs}")
    print(f"Lower convergents below the cap: {lower}")
    print(f"Candidates for the wider inequality, all rejected by the narrower one: {candidates}")
    print(f"Digits in the first such exponent: {first_size}")
    print(f"SHA-256 of comma-separated certified coefficients: {sha}")


if __name__ == "__main__":
    main()
