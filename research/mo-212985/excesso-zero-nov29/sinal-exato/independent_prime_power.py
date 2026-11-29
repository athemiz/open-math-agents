from decimal import Decimal, localcontext
from fractions import Fraction
from math import ceil, floor, isqrt


MAX_EXPONENT = 10_000
START = 36_200_000_000_000
BASE_BOUND = 1 << 21


def enclosed_log(integer):
    with localcontext() as context:
        context.prec = 36
        rounded = Decimal(integer).ln()
        return Fraction(rounded.next_minus()), Fraction(rounded.next_plus())


def odd_primes(limit):
    composite = bytearray(limit // 2)
    for p in range(3, isqrt(limit) + 1, 2):
        if not composite[p // 2]:
            for multiple in range(p * p, limit, 2 * p):
                composite[multiple // 2] = 1
    for p in range(3, limit, 2):
        if not composite[p // 2]:
            yield p


def within_axler(cutoff, mass, log_low, log_high):
    test_value = Fraction(2 * mass, cutoff * cutoff)
    lower = Fraction(3, 10) / log_high ** 4
    upper = Fraction(53, 40) / log_low ** 4
    for exponent, coefficient in [(1, 1), (2, Fraction(1, 2)), (3, Fraction(1, 2))]:
        lower += coefficient / log_high ** exponent
        upper += coefficient / log_low ** exponent
    return lower < test_value < upper


def scan():
    log_two_low, log_two_high = enclosed_log(2)
    assert BASE_BOUND > 8 * MAX_EXPONENT * 21 * log_two_high
    lower_correction = Fraction(1, 4 * START)
    upper_correction = Fraction(1, START)
    near = []
    survivors = []
    for q in odd_primes(BASE_BOUND):
        log_q_low, log_q_high = enclosed_log(q)
        gap = 1
        q_power = q
        while q_power < 8 * MAX_EXPONENT * log_q_high:
            for c, c_log_low, c_log_high in ((1, 0, 0), (2, log_two_low, log_two_high)):
                ratio = Fraction(2 * q_power, c * c)
                if ratio <= 100:
                    continue
                inverse = 1 / ratio
                z_center = (ratio + 2 + inverse) / 4
                lower_log = z_center + Fraction(1, 2) - lower_correction
                upper_log = z_center + Fraction(13, 25)
                index_min = max(gap + 1, ceil((lower_log - inverse + c_log_low) / log_q_high))
                index_max = min((MAX_EXPONENT + gap) // 2,
                                floor((upper_log + c_log_high) / log_q_low))
                for j in range(index_min, index_max + 1):
                    log_lower = j * log_q_low - c_log_high + inverse - inverse ** 2 / 2
                    log_upper = j * log_q_high - c_log_low + inverse
                    if log_lower - upper_correction >= upper_log or log_upper <= lower_log:
                        continue
                    i = j - gap
                    cutoff = (c * q ** i + (2 // c) * q ** j - 1) // 2
                    if cutoff <= START:
                        continue
                    mass = q ** (i + j)
                    log_b_low, log_b_high = enclosed_log(cutoff)
                    actual_z = Fraction(cutoff * (cutoff + 1), 2 * mass)
                    if actual_z <= log_b_low - Fraction(13, 25):
                        continue
                    if actual_z >= log_b_high - Fraction(1, 2):
                        continue
                    assert log_b_high - Fraction(13, 25) < actual_z < log_b_low - Fraction(1, 2)
                    record = (i + j, q, i, j, c)
                    near.append(record)
                    if within_axler(cutoff, mass, log_b_low, log_b_high):
                        survivors.append(record)
            gap += 1
            q_power *= q
    return sorted(near), sorted(survivors)


if __name__ == '__main__':
    near, survivors = scan()
    print(f'Candidates within the first envelope: {len(near)}')
    print(f'Candidates within both Axler bounds: {len(survivors)}')
    for item in survivors:
        print(item)
    assert len(near) == 101
    assert not survivors
