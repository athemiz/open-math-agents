import argparse
import json
from collections import Counter
from fractions import Fraction
from pathlib import Path
from math import gcd, isqrt
from runpy import run_path


HERE = Path(__file__).resolve().parent
START = 36_200_000_000_000
MIN_QUOTIENT_PARAMETER = 122
shared = run_path(str(HERE.parent / 'sinal-exato' / 'check_prime_power.py'))
SCALE = shared['SCALE']
TERMS = shared['TERMS']
log_bounds = shared['log_bounds']
LOG_TWO_LOW = shared['LOG_TWO_LOW']
LOG_TWO_HIGH = shared['LOG_TWO_HIGH']
axler_polynomial = shared['axler_polynomial']


def divisors(value):
    for divisor in range(1, isqrt(value) + 1):
        if value % divisor == 0:
            yield divisor
            complement = value // divisor
            if complement != divisor:
                yield complement


def seeds(residue_limit):
    for residue in range(-residue_limit, residue_limit + 1):
        discriminant = 8 * residue + 1
        if discriminant < 0:
            category = 'negative'
        elif isqrt(discriminant) ** 2 == discriminant:
            category = 'triangular_wrong_gcd'
        else:
            category = 'nonnegative_nontriangular'
        for common in range(1, isqrt(abs(discriminant)) + 1, 2):
            if discriminant % (common * common):
                continue
            reduced = discriminant // (common * common)
            if reduced == 1:
                continue
            if reduced > 0:
                limit = min(isqrt(reduced - 1), reduced // MIN_QUOTIENT_PARAMETER)
            else:
                limit = isqrt((-reduced) // (MIN_QUOTIENT_PARAMETER - 2))
            for left in range(1, limit + 1):
                for right in divisors(abs(left * left - reduced)):
                    if right <= left or (right + left) % 2 == 0 or gcd(left, right) != 1:
                        continue
                    if reduced < 0 and left * (right - left) > -reduced:
                        continue
                    n, remainder = divmod(left * left + right * right - reduced, left * right)
                    if remainder == 0 and n >= MIN_QUOTIENT_PARAMETER and n % 4 == 2:
                        yield category, residue, common, left, right, n


def inspect_orbit(residue, common, first_left, first_right, n):
    envelope_low = SCALE * (250 * n + 999) // 1000
    envelope_high = (SCALE * (250 * n + 1021) + 999) // 1000
    left, right = first_left, first_right
    step = 0
    while True:
        cutoff = (common * (left + right) - 1) // 2
        bits = cutoff.bit_length()
        if (bits - 1) * LOG_TWO_LOW > envelope_high:
            break
        if cutoff > START and bits * LOG_TWO_HIGH >= envelope_low:
            log_low, log_high = log_bounds(cutoff)
            if log_low > envelope_high:
                break
            if log_high >= envelope_low:
                twice_mass = common * common * left * right
                mass = twice_mass // 2
                index = (common * (right - left) - 1) // 2
                target = index * (index + 1) // 2
                assert twice_mass % 2 == 0 and target == cutoff * (cutoff + 1) // 2 - mass
                assert target - residue == ((n - 2) // 4) * mass
                ratio = Fraction(twice_mass, cutoff * cutoff)
                lower = axler_polynomial(Fraction(SCALE, log_high), Fraction(3, 10))
                upper = axler_polynomial(Fraction(SCALE, log_low), Fraction(53, 40))
                if ratio <= lower:
                    rejection = 'below_axler_lower_bound'
                elif ratio >= upper:
                    rejection = 'above_axler_upper_bound'
                else:
                    rejection = None
                yield dict(residue=residue, gcd=common, n=n, seed=[first_left, first_right],
                           step=step, cutoff=str(cutoff), triangular_index=str(index),
                           required_prime_sum=str(mass), rejection=rejection)
        left, right = right, n * right - left
        step += 1


def scan(residue_limit):
    assert 9 * SCALE < 4 * (2 * TERMS + 1) * 3 ** (2 * TERMS + 1)
    low, high = log_bounds(START)
    assert 31 * SCALE < low <= high < 32 * SCALE
    assert START * START > 64 * 1000 * residue_limit
    seed_counts = Counter()
    envelope_counts = Counter()
    rejection_counts = Counter()
    maximum_n = 0
    envelope = []
    for category, residue, common, left, right, n in seeds(residue_limit):
        seed_counts[category] += 1
        maximum_n = max(maximum_n, n)
        for candidate in inspect_orbit(residue, common, left, right, n):
            envelope_counts[category] += 1
            rejection_counts[candidate['rejection'] or 'unresolved'] += 1
            envelope.append(candidate)
    envelope.sort(key=lambda row: (row['residue'], row['gcd'], row['seed'], row['n'], row['step']))
    return dict(cutoff_exclusive=START, maximum_absolute_residue=residue_limit,
                seed_counts=dict(seed_counts), envelope_counts=dict(envelope_counts),
                maximum_quotient_parameter=maximum_n, rejection_counts=dict(rejection_counts),
                unresolved=sum(row['rejection'] is None for row in envelope), envelope=envelope)


def small_cases(residue_limit):
    archive = HERE.parent.parent / 'cobertura_36t.json'
    records = json.loads(archive.read_text(encoding='utf-8'))['all_triangular_nonprime_pairs']
    result = []
    for row in records:
        cutoff, target = row['Endpoint'], int(row['Sum'])
        mass = cutoff * (cutoff + 1) // 2 - target
        if mass == 0:
            continue
        residues = list(range(-residue_limit + (target + residue_limit) % mass,
                              residue_limit + 1, mass))
        if residues:
            result.append(dict(cutoff=cutoff, prime_sum=mass, target=target, residues=residues))
    return result


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--max-residue', type=int, default=1000)
    parser.add_argument('--output', type=Path)
    parser.add_argument('--check', type=Path)
    options = parser.parse_args()
    if options.max_residue < 1:
        parser.error('--max-residue must be positive')
    result = scan(options.max_residue)
    result['small_cases'] = small_cases(options.max_residue)
    summary = {key: value for key, value in result.items() if key not in {'envelope', 'small_cases'}}
    print(json.dumps(summary, indent=2))
    if options.output:
        options.output.write_text(json.dumps(result, indent=2) + '\n', encoding='utf-8')
    if options.check:
        assert json.loads(options.check.read_text(encoding='utf-8')) == result
    for candidate in result['envelope']:
        if candidate['rejection'] is None:
            print(json.dumps(candidate, indent=2))


if __name__ == '__main__':
    main()
