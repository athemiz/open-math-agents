import argparse
from bisect import bisect_left
from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import accumulate
import json
from math import ceil, floor, isqrt
from pathlib import Path

from check_cofactors import DEFAULT_START, SCALE, axler_polynomial, refinements, scan


REPORT = Path(__file__).with_name('cofactor_report.json')
COFACTOR_LIMIT = 60
EXPONENT_LIMIT = 1000
SMALL_CUTOFF_LIMIT = 989
SMALL_PRIME_LIMIT = 2500


def is_prime(number):
    return number >= 2 and all(number % divisor for divisor in range(2, isqrt(number) + 1))


def cofactor_representations(mass):
    representations = []
    for cofactor in range(1, min(COFACTOR_LIMIT, mass) + 1):
        if mass % cofactor:
            continue
        power = mass // cofactor
        if power == 1:
            continue
        prime = next((d for d in range(2, isqrt(power) + 1) if power % d == 0), power)
        exponent = 0
        while power % prime == 0:
            power //= prime
            exponent += 1
        if power == 1 and exponent <= EXPONENT_LIMIT:
            representations.append({'M': cofactor, 'prime': prime, 'exponent': exponent})
    return representations


def direct_small_prefixes():
    primes = [n for n in range(2, SMALL_PRIME_LIMIT + 1) if is_prime(n)]
    prime_set = set(primes)
    prime_prefixes = list(accumulate(primes))
    prime_sum = 0
    nonprime_sum = 0
    results = []
    for cutoff in range(1, SMALL_CUTOFF_LIMIT + 1):
        if cutoff in prime_set:
            prime_sum += cutoff
            continue
        nonprime_sum += cutoff
        discriminant = 8 * nonprime_sum + 1
        root = isqrt(discriminant)
        if root * root != discriminant:
            continue
        representations = cofactor_representations(prime_sum)
        if not representations:
            continue
        crossing = bisect_left(prime_prefixes, nonprime_sum)
        assert 0 < crossing < len(primes)
        results.append({
            'B': cutoff,
            't': (root - 1) // 2,
            'P_B': prime_sum,
            'C_B': nonprime_sum,
            'representations': representations,
            'crossing_prime': primes[crossing],
            'previous_prime': primes[crossing - 1],
            'P_crossing': prime_prefixes[crossing],
            'P_previous': prime_prefixes[crossing - 1],
            'upper_excess': prime_prefixes[crossing] - nonprime_sum,
        })
    assert [item['B'] for item in results] == [9, 34, 989]
    return results


def decimal_margin_lower(value):
    assert 0 < value < 1
    scaled = value
    exponent = 0
    while scaled < 1:
        scaled *= 10
        exponent -= 1
    mantissa = floor(100 * scaled)
    return f'{mantissa // 100}.{mantissa % 100:02d}e{exponent}'


def make_report():
    bound, coarse, quartic, unresolved = scan(COFACTOR_LIMIT, EXPONENT_LIMIT)
    assert len(quartic) == 7 and not unresolved
    models = []
    for (m, prime, i, j, u, v, cutoff), (source, direction, margin) in quartic:
        model_h = u * prime ** i
        model_J = v * prime ** j
        models.append({
            'm': m,
            'prime': prime,
            'i': i,
            'j': j,
            'u': u,
            'v': v,
            'B': str(cutoff),
            't': str((model_J - model_h - 1) // 2),
            'required_P_B': str(m * prime ** (i + j)),
            'separating_bound': source,
            'model_side': 'above' if direction == 1 else 'below',
            'normalized_margin_at_least': decimal_margin_lower(margin),
        })
    return {
        'max_cofactor': COFACTOR_LIMIT,
        'max_exponent': EXPONENT_LIMIT,
        'large_cutoff_exclusive': DEFAULT_START,
        'base_sieve_limit': bound,
        'first_envelope_count': sum(coarse.values()),
        'quartic_count': len(quartic),
        'remaining_count': len(unresolved),
        'normalized_margin_units': '2 * prime sum / B^2',
        'quartic_models': models,
        'direct_small_lower_limit': SMALL_CUTOFF_LIMIT,
        'direct_small_prime_limit': SMALL_PRIME_LIMIT,
        'direct_small_prefixes': direct_small_prefixes(),
    }


def check_report(report):
    assert report['max_cofactor'] == COFACTOR_LIMIT
    assert report['max_exponent'] == EXPONENT_LIMIT
    assert report['large_cutoff_exclusive'] == DEFAULT_START
    assert report['base_sieve_limit'] == 2 ** 23
    assert report['first_envelope_count'] == 14642
    assert report['quartic_count'] == len(report['quartic_models']) == 7
    assert report['remaining_count'] == 0
    assert report['direct_small_lower_limit'] == SMALL_CUTOFF_LIMIT
    assert report['direct_small_prime_limit'] == SMALL_PRIME_LIMIT
    assert report['direct_small_prefixes'] == direct_small_prefixes()
    assert len({model['B'] for model in report['quartic_models']}) == 7

    with localcontext() as context:
        context.prec = 55
        for model in report['quartic_models']:
            m, prime, u, v, i, j = (model[key] for key in ('m', 'prime', 'u', 'v', 'i', 'j'))
            assert is_prime(prime) and m % prime != 0
            assert u * v == 2 * m and (u + v) % 2 == 1
            assert 1 <= i < j and i + j <= EXPONENT_LIMIT
            h, J = u * prime ** i, v * prime ** j
            B, t = (h + J - 1) // 2, (J - h - 1) // 2
            mass = m * prime ** (i + j)
            assert B == int(model['B']) and B > DEFAULT_START
            assert t == int(model['t']) and mass == int(model['required_P_B'])

            # This independently encloses the logarithm of the complete integer B.
            # The search instead assembles its interval from logarithms of the factors.
            rounded_log = Decimal(B).ln()
            lower = floor(SCALE * Fraction(rounded_log.next_minus()))
            upper = ceil(SCALE * Fraction(rounded_log.next_plus()))
            actual_z = Fraction(B * (B + 1), 2 * mass)
            assert Fraction(upper, SCALE) - Fraction(13, 25) < actual_z
            assert actual_z < Fraction(lower, SCALE) - Fraction(1, 2)
            target_mass = Fraction(2 * mass, B * B)
            assert axler_polynomial(Fraction(SCALE, lower), Fraction(3, 10)) < target_mass
            assert target_mass < axler_polynomial(Fraction(SCALE, upper), Fraction(53, 40))

            source, direction, margin = refinements(B, mass, lower, upper)
            assert source == model['separating_bound']
            assert direction == {'above': 1, 'below': -1}[model['model_side']]
            assert margin >= Fraction(model['normalized_margin_at_least']) > 0


def main():
    parser = argparse.ArgumentParser(description='Verify selected cofactor models and their direct small controls.')
    parser.add_argument('--regenerate', action='store_true', help='repeat the full scan and rebuild the JSON')
    options = parser.parse_args()
    if options.regenerate:
        report = make_report()
        check_report(report)
        REPORT.write_text(json.dumps(report, ensure_ascii=False, indent=2) + '\n', encoding='utf-8')
    else:
        report = json.loads(REPORT.read_text(encoding='utf-8'))
        check_report(report)
    print('Checked seven models against direct logarithms and explicit prime-sum bounds.')
    print('Recomputed the three small lower prefixes and their first upper crossings by trial division.')


if __name__ == '__main__':
    main()
