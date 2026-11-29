import argparse
from fractions import Fraction
from math import isqrt


SCALE = 1 << 80
TERMS = 32
DEFAULT_START = 36_200_000_000_000


def unit_log_bounds(numerator, denominator):
    """Enclose SCALE*log(numerator/denominator) on [1, 2]."""
    assert denominator <= numerator <= 2 * denominator
    difference = numerator - denominator
    total = numerator + denominator
    scaled_sum = 0
    term_numerator = 2 * SCALE * difference
    term_denominator = total
    for k in range(TERMS):
        scaled_sum += term_numerator // ((2 * k + 1) * term_denominator)
        term_numerator *= difference * difference
        term_denominator *= total * total
    return scaled_sum, scaled_sum + TERMS + 1


LOG_TWO_LOW, LOG_TWO_HIGH = unit_log_bounds(2, 1)


def log_bounds(numerator, denominator=1):
    power = numerator.bit_length() - denominator.bit_length()
    if power >= 0:
        denominator <<= power
    else:
        numerator <<= -power
    if numerator < denominator:
        numerator *= 2
        power -= 1
    lower, upper = unit_log_bounds(numerator, denominator)
    if power >= 0:
        return lower + power * LOG_TWO_LOW, upper + power * LOG_TWO_HIGH
    return lower + power * LOG_TWO_HIGH, upper + power * LOG_TWO_LOW


def primes_up_to(bound):
    mask = bytearray(b'\1') * (bound + 1)
    mask[:2] = b'\0\0'
    for prime in range(2, isqrt(bound) + 1):
        if mask[prime]:
            start = prime * prime
            mask[start::prime] = b'\0' * ((bound - start) // prime + 1)
    return (prime for prime in range(3, bound + 1, 2) if mask[prime])


def axler_polynomial(inverse_log, quartic):
    return inverse_log * (1 + inverse_log * (Fraction(1, 2) + inverse_log * (
        Fraction(1, 2) + inverse_log * quartic)))


def find_survivors(max_exponent, start):
    assert start >= DEFAULT_START
    assert log_bounds(start)[0] > 31 * SCALE
    assert 16 * SCALE < 9 * (2 * TERMS + 1) * 3 ** (2 * TERMS + 1)
    assert 0 < LOG_TWO_LOW <= LOG_TWO_HIGH < SCALE

    base_bound = 2
    while base_bound <= 8 * max_exponent * (base_bound.bit_length() - 1):
        base_bound *= 2

    start_log_low, _ = log_bounds(start)
    log_correction = SCALE // start + 1
    ratio_correction = SCALE // (4 * start) + 1
    near = []
    survivors = []
    for prime in primes_up_to(base_bound):
        log_prime_low, log_prime_high = log_bounds(prime)
        power = prime
        gap = 1
        while power * SCALE < 8 * max_exponent * log_prime_high:
            for c in (1, 2):
                ratio_numerator = 2 * power
                ratio_denominator = c * c
                center_numerator = (ratio_numerator + ratio_denominator) ** 2
                center_denominator = 4 * ratio_numerator * ratio_denominator
                center_scaled = SCALE * center_numerator // center_denominator
                first = max(gap + 1, (center_scaled - SCALE) // log_prime_high + 1)
                last = min((max_exponent + gap) // 2,
                           (center_scaled + 1 + 2 * SCALE) // log_prime_low)
                if first > last:
                    continue

                factor_low, factor_high = log_bounds(
                    ratio_numerator + ratio_denominator, c * ratio_numerator)
                for j in range(first, last + 1):
                    w_low = j * log_prime_low + factor_low - log_correction
                    w_high = j * log_prime_high + factor_high
                    if w_high <= start_log_low:
                        continue
                    if 2 * (center_scaled - ratio_correction) >= 2 * w_high - SCALE:
                        continue
                    if 25 * (center_scaled + 1) <= 25 * w_low - 13 * SCALE:
                        continue

                    i = j - gap
                    left = c * prime ** i
                    right = (2 // c) * prime ** j
                    cutoff = (left + right - 1) // 2
                    if cutoff <= start:
                        continue
                    target_mass = prime ** (i + j)
                    candidate = (i + j, prime, i, j, c)
                    near.append(candidate)
                    actual = Fraction(2 * target_mass, cutoff * cutoff)
                    lower_mass = axler_polynomial(Fraction(SCALE, w_high), Fraction(3, 10))
                    upper_mass = axler_polynomial(Fraction(SCALE, w_low), Fraction(53, 40))
                    if lower_mass < actual < upper_mass:
                        survivors.append(candidate)
            power *= prime
            gap += 1
    return base_bound, sorted(near), sorted(survivors)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--max-exponent', type=int, default=10_000)
    parser.add_argument('--start', type=int, default=DEFAULT_START)
    options = parser.parse_args()
    assert options.max_exponent >= 1
    bound, near, survivors = find_survivors(options.max_exponent, options.start)
    print(f'Maximum exponent: {options.max_exponent}')
    print(f'Cutoff strictly above: {options.start}')
    print(f'Prime bases checked through: {bound}')
    print(f'Candidates within the first envelope: {len(near)}')
    print(f'Candidates within both Axler bounds: {len(survivors)}')
    for candidate in survivors:
        print(candidate)
    if options.start == DEFAULT_START and options.max_exponent == 10_000:
        assert len(near) == 101
        assert not survivors


if __name__ == '__main__':
    main()
