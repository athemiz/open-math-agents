import argparse
import json
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction
from math import floor, gcd, isqrt
from pathlib import Path


START = 36_200_000_000_000


def enclosed_log(number):
    with localcontext() as context:
        context.prec = 42
        logarithm = Decimal(number).ln()
        return Fraction(logarithm.next_minus()), Fraction(logarithm.next_plus())


def positive_seeds(c):
    for left in range(1, isqrt(c - 1) + 1):
        difference = c - left * left
        for companion in range(1, difference // (122 * left) + 1):
            right, remainder = divmod(difference, companion)
            if remainder == 0:
                yield left, right, right - companion


def negative_seeds(c):
    for left in range(1, isqrt((-c) // 120) + 1):
        product = left * left - c
        for right in range(left + 1, product // left + 1, 2):
            companion, remainder = divmod(product, right)
            if remainder == 0:
                yield left, right, right + companion


def candidate_seeds(residue_limit):
    for residue in range(-residue_limit, residue_limit + 1):
        discriminant = 8 * residue + 1
        category = 'negative' if residue < 0 else 'nonnegative_nontriangular'
        if discriminant > 0 and isqrt(discriminant) ** 2 == discriminant:
            category = 'triangular_wrong_gcd'
        for common in range(1, isqrt(abs(discriminant)) + 1):
            c, remainder = divmod(discriminant, common * common)
            if remainder or c == 1:
                continue
            choices = positive_seeds(c) if c > 0 else negative_seeds(c)
            for left, right, sum_of_roots in choices:
                n, remainder = divmod(sum_of_roots, left)
                if remainder == 0 and n >= 122 and n % 4 == 2:
                    if (left + right) % 2 == 1 and gcd(left, right) == 1:
                        yield category, residue, common, left, right, n


def mass_bounds(log_low, log_high):
    lower = 1 / log_high + 1 / (2 * log_high ** 2) + 1 / (2 * log_high ** 3)
    upper = 1 / log_low + 1 / (2 * log_low ** 2) + 1 / (2 * log_low ** 3)
    return lower + Fraction(3, 10) / log_high ** 4, upper + Fraction(53, 40) / log_low ** 4


def independent_scan(residue_limit):
    log_two_low, log_two_high = enclosed_log(2)
    seed_counts = Counter()
    envelope_counts = Counter()
    envelope = []
    maximum_n = 0
    for category, residue, common, first_left, first_right, n in candidate_seeds(residue_limit):
        seed_counts[category] += 1
        maximum_n = max(maximum_n, n)
        lower_log = Fraction(n, 4) + Fraction(999, 1000)
        upper_log = Fraction(n, 4) + Fraction(1021, 1000)
        first_bit_length = floor(lower_log / log_two_high) + 1
        last_bit_length = floor(upper_log / log_two_low) + 1
        previous, current = first_left, first_right
        step = 0
        while True:
            cutoff = (common * (previous + current) - 1) // 2
            length = cutoff.bit_length()
            if length > last_bit_length:
                break
            if cutoff > START and length >= first_bit_length:
                low, high = enclosed_log(cutoff)
                if low > upper_log:
                    break
                if high >= lower_log:
                    index = cutoff - common * previous
                    mass = cutoff * (cutoff + 1) // 2 - index * (index + 1) // 2
                    lower_mass, upper_mass = mass_bounds(low, high)
                    ratio = Fraction(2 * mass, cutoff * cutoff)
                    rejection = None
                    if ratio <= lower_mass:
                        rejection = 'below_axler_lower_bound'
                    if ratio >= upper_mass:
                        rejection = 'above_axler_upper_bound'
                    envelope_counts[category] += 1
                    envelope.append(dict(residue=residue, gcd=common, n=n, seed=[first_left, first_right],
                                         step=step, cutoff=str(cutoff), triangular_index=str(index),
                                         required_prime_sum=str(mass), rejection=rejection))
            previous, current = current, n * current - previous
            step += 1
    envelope.sort(key=lambda row: (row['residue'], row['gcd'], row['seed'], row['n'], row['step']))
    return seed_counts, envelope_counts, maximum_n, envelope


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('archive', nargs='?', type=Path, default=Path(__file__).with_name('remainders.json'))
    options = parser.parse_args()
    archive = json.loads(options.archive.read_text(encoding='utf-8'))
    assert archive['cutoff_exclusive'] == START
    seeds, counts, maximum, envelope = independent_scan(archive['maximum_absolute_residue'])
    assert seeds == archive['seed_counts']
    assert counts == archive['envelope_counts']
    assert maximum == archive['maximum_quotient_parameter']
    assert envelope == archive['envelope']
    assert archive['unresolved'] == sum(candidate['rejection'] is None for candidate in envelope)
    print(f'{sum(seeds.values())} seeds and {len(envelope)} candidates agree. Unresolved: {archive["unresolved"]}.')
