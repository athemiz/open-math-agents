import argparse
from collections import Counter
from fractions import Fraction
from math import factorial, isqrt
from pathlib import Path
import json
import sys


sys.path.insert(0, str(Path(__file__).resolve().parent.parent / 'sinal-exato'))
from check_prime_power import DEFAULT_START, SCALE, axler_polynomial, log_bounds, primes_up_to


def refinements(cutoff, mass, log_lower, log_upper):
    """Separate the exact model from the prime sum using li and explicit bounds."""
    lower_w = Fraction(log_lower, SCALE)
    upper_w = Fraction(log_upper, SCALE)
    terms = 12
    lower_li = sum(Fraction(factorial(k), 2 ** k) / upper_w ** (k + 1)
                   for k in range(terms)) - 4 / (cutoff * lower_w)
    upper_li = sum(Fraction(factorial(k), 2 ** k) / lower_w ** (k + 1)
                   for k in range(terms)) + Fraction(4, cutoff)
    upper_li += Fraction(2 * factorial(terms), 2 ** terms) / lower_w ** (terms + 1)

    errors = [('Axler 1.3', Fraction(1, 2) / lower_w ** 4)]
    if cutoff <= 10 ** 19:
        buthe_error = Fraction(39, 10) / (lower_w * isqrt(cutoff))
        buthe_error += Fraction(20_000_000, cutoff ** 2)
        errors.append(('Büthe 2', buthe_error))
    initial = 6 * 10 ** 21
    if cutoff > initial and upper_w < 100:
        assert log_bounds(initial)[0] > 50 * SCALE
        assert 200 * Fraction(10, 27) ** 25 + Fraction(112, 10 ** 11) < Fraction(5, 10 ** 9)
        theta_error = Fraction(2, 10 ** 8) / lower_w + Fraction(8 * initial ** 2, cutoff ** 2)
        errors.append(('Broadbent et al., Table 8', theta_error))

    actual = Fraction(2 * mass, cutoff ** 2)
    for theorem, error in errors:
        if actual < lower_li - error:
            return theorem, -1, lower_li - error - actual
        if actual > upper_li + error:
            return theorem, 1, actual - upper_li - error
    return 'inconclusive', 0, Fraction(0)


def scan(max_cofactor, max_exponent):
    start = DEFAULT_START
    start_log_lower, _ = log_bounds(start)
    assert 5 * start_log_lower > 156 * SCALE
    assert max_cofactor <= 60

    maximum_total = max_exponent + 3
    global_multiplier = 8 * max_cofactor * (maximum_total + 4)
    base_bound = 2
    while base_bound * SCALE <= global_multiplier * log_bounds(base_bound)[1]:
        base_bound *= 2

    bases = [(prime, *log_bounds(prime)) for prime in primes_up_to(base_bound)]
    cutoff_correction = SCALE // start + 1
    ratio_correction = SCALE // (4 * start) + 1
    coarse = Counter()
    quartic = []
    unresolved = []
    for m in range(1, max_cofactor + 1):
        for u in range(1, 2 * m + 1):
            if (2 * m) % u:
                continue
            v = (2 * m) // u
            if (u - v) % 2 == 0:
                continue
            fixed_log_lower, fixed_log_upper = log_bounds(v, 2)
            coarse_multiplier = 4 * u * (maximum_total + 4)
            for prime, prime_log_lower, prime_log_upper in bases:
                if v * prime * SCALE >= coarse_multiplier * prime_log_upper:
                    # The bound uses the monotone true ratio prime/log(prime). To break
                    # safely, certify it with an upper logarithm at this prime.
                    break
                if m % prime == 0:
                    continue
                absorption = 0
                power_cofactor = m * prime
                while power_cofactor <= max_cofactor:
                    absorption += 1
                    power_cofactor *= prime
                maximum_here = max_exponent + absorption
                power = prime
                gap = 1
                local_bound = 4 * u * (maximum_here + 4) * prime_log_upper
                while v * power * SCALE < local_bound:
                    ratio_numerator = v * power
                    if ratio_numerator > 120 * u:
                        center_numerator = (ratio_numerator + u) ** 2
                        center_denominator = 4 * ratio_numerator * u
                        z_lower = SCALE * center_numerator // center_denominator
                        first = max(gap + 1, 1 + (
                            100 * (z_lower - ratio_correction - fixed_log_upper) + 49 * SCALE
                        ) // (100 * prime_log_upper))
                        last = min((maximum_here + gap) // 2, (
                            25 * (z_lower + 1 + cutoff_correction - fixed_log_lower) + 13 * SCALE
                        ) // (25 * prime_log_lower))
                        for j in range(first, last + 1):
                            factor_lower, factor_upper = log_bounds(ratio_numerator + u, 2 * power)
                            w_lower = j * prime_log_lower + factor_lower - cutoff_correction
                            w_upper = j * prime_log_upper + factor_upper
                            if w_upper <= start_log_lower:
                                continue
                            if 2 * (z_lower - ratio_correction) >= 2 * w_upper - SCALE:
                                continue
                            if 25 * (z_lower + 1) <= 25 * w_lower - 13 * SCALE:
                                continue

                            i = j - gap
                            h = u * prime ** i
                            J = v * prime ** j
                            cutoff = (h + J - 1) // 2
                            if cutoff <= start:
                                continue
                            mass = m * prime ** (i + j)
                            actual_z = Fraction(cutoff * (cutoff + 1), 2 * mass)
                            if actual_z <= Fraction(w_lower, SCALE) - Fraction(13, 25):
                                continue
                            if actual_z >= Fraction(w_upper, SCALE) - Fraction(1, 2):
                                continue
                            assert Fraction(w_upper, SCALE) - Fraction(13, 25) < actual_z
                            assert actual_z < Fraction(w_lower, SCALE) - Fraction(1, 2)
                            coarse[m] += 1

                            actual = Fraction(2 * mass, cutoff ** 2)
                            low = axler_polynomial(Fraction(SCALE, w_upper), Fraction(3, 10))
                            high = axler_polynomial(Fraction(SCALE, w_lower), Fraction(53, 40))
                            if low < actual < high:
                                model = (m, prime, i, j, u, v, cutoff)
                                result = refinements(cutoff, mass, w_lower, w_upper)
                                quartic.append((model, result))
                                if result[1] == 0:
                                    unresolved.append(model)
                    power *= prime
                    gap += 1
    return base_bound, coarse, quartic, unresolved


def factor(number, primes):
    factors = Counter()
    for prime in primes:
        if prime * prime > number:
            break
        while number % prime == 0:
            factors[prime] += 1
            number //= prime
    if number > 1:
        factors[number] += 1
    return factors


def small_controls(max_cofactor, max_exponent):
    archive = Path(__file__).resolve().parent.parent.parent / 'cobertura_36t.json'
    rows = json.loads(archive.read_text())['all_triangular_nonprime_pairs']
    assert len(rows) == 21
    divisors = [2, *primes_up_to(isqrt(max(row['Endpoint'] + row['Index'] + 1 for row in rows)))]
    controls = []
    for row in rows:
        cutoff, t = row['Endpoint'], row['Index']
        h, J = cutoff - t, cutoff + t + 1
        if h == 0:
            continue
        mass = h * J // 2
        assert mass * 2 + 2 * int(row['Sum']) == cutoff * (cutoff + 1)
        factors = factor(h, divisors) + factor(J, divisors)
        factors[2] -= 1
        for prime, valuation in sorted(factors.items()):
            for exponent in range(1, min(valuation, max_exponent) + 1):
                cofactor = mass // prime ** exponent
                if cofactor <= max_cofactor:
                    controls.append((cutoff, cofactor, prime, exponent, row['Above']))
    assert [row for row in controls if row[-1] == 0] == [(9, 1, 17, 1, 0)]
    return sorted(controls)


def scientific_lower(value):
    if not value:
        return 'zero'
    scale = 1
    power = 0
    while scale * value < 1:
        scale *= 10
        power -= 1
    return f'{(100 * value * scale) // 1}/100 * 10^{power}'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--max-cofactor', type=int, choices=range(1, 61), default=60)
    parser.add_argument('--max-exponent', type=int, default=1000)
    options = parser.parse_args()
    assert options.max_exponent >= 1
    bound, coarse, quartic, unresolved = scan(options.max_cofactor, options.max_exponent)
    print(f'Prime bases through {bound}, first envelope: {sum(coarse.values())}')
    print(f'Quartic envelope: {len(quartic)}')
    for model, (theorem, sign, margin) in quartic:
        print(model, theorem, sign, scientific_lower(margin))
    print(f'Surviving all bounds: {len(unresolved)}')
    if options.max_cofactor == 60 and options.max_exponent == 1000:
        assert sum(coarse.values()) == 14642
        assert len(quartic) == 7
        assert not unresolved
    print('Archived matching models (B, M, prime, a, upper excess):')
    for control in small_controls(options.max_cofactor, options.max_exponent):
        print(control)


if __name__ == '__main__':
    main()
