import argparse
from fractions import Fraction
from math import factorial, isqrt
from pathlib import Path
import sys


sys.path.insert(0, str(Path(__file__).resolve().parent.parent / 'cofatores'))
from check_cofactors import DEFAULT_START, SCALE, axler_polynomial, log_bounds, refinements, scientific_lower


MAX_N = 1_000_000
ROOT_SCALE = 1 << 64


def binet_logs(n):
    root_floor = isqrt((n * n - 4) * ROOT_SCALE * ROOT_SCALE)
    lambda_numerator = n * ROOT_SCALE + root_floor
    lambda_lower = log_bounds(lambda_numerator, 2 * ROOT_SCALE)[0]
    lambda_upper = log_bounds(lambda_numerator + 1, 2 * ROOT_SCALE)[1]
    L_numerator = 2 * ROOT_SCALE + lambda_numerator
    L_lower = log_bounds(L_numerator, 4 * (root_floor + 1))[0]
    L_upper = log_bounds(L_numerator + 1, 4 * root_floor)[1]
    return lambda_lower, lambda_upper, L_lower, L_upper


def recurrence_pair(n, m):
    current, following = 0, 1
    for _ in range(m):
        current, following = following, n * following - current
    return current, following


def exclude_model(n, g, m):
    u, v = recurrence_pair(n, m)
    h, J = g * u, g * v
    cutoff, t = (h + J - 1) // 2, (J - h - 1) // 2
    mass = h * J // 2
    triangular_remainder = (g * g - 1) // 8
    assert h + J == 2 * cutoff + 1
    assert J - h == 2 * t + 1
    assert 2 * mass == h * J
    assert t * (t + 1) // 2 == (n - 2) // 4 * mass + triangular_remainder
    assert cutoff * (cutoff + 1) // 2 - mass == t * (t + 1) // 2
    if cutoff <= DEFAULT_START:
        return cutoff, t, mass, 'old range', 1, Fraction(0)

    w_lo, w_hi = log_bounds(cutoff)
    target = Fraction(2 * mass, cutoff * cutoff)
    source, side, margin = refinements(cutoff, mass, w_lo, w_hi)
    if not side and cutoff >= 10 ** 19:
        # Büthe up to 10^19 and Broadbent et al., Table 14, above 10^19.
        log_low = Fraction(w_lo, SCALE)
        log_high = Fraction(w_hi, SCALE)
        li_lower = sum(Fraction(factorial(k), 2 ** k) / log_high ** (k + 1)
                       for k in range(12)) - 4 / (cutoff * log_low)
        theta_error = Fraction(8, 10 ** 8) / log_low + Fraction(20_000_000, cutoff ** 2)
        if target < li_lower - theta_error:
            source, side, margin = 'Büthe + Broadbent et al., Table 14', -1, li_lower - theta_error - target
    return cutoff, t, mass, source, side, margin


def scan(max_n):
    assert DEFAULT_START > 2 ** 45
    g_logs = [(g, *log_bounds(g)) for g in range(1, 90, 2)]
    first_envelope = 0
    quartic = []
    for n in range(122, max_n + 1, 4):
        lambda_lo, lambda_hi, L_lo, L_hi = binet_logs(n)
        shift = max(45, min(100, n // 4))
        correction = Fraction(1, 2 ** shift)
        log_correction = (SCALE + 2 ** shift - 1) >> shift
        upper_correction = (2001 * SCALE + 2 ** shift - 1) >> shift
        z0_scaled = (n + 2) * SCALE // 4
        earliest_w = (n + 4) * SCALE // 4
        latest_w0 = z0_scaled + (13 * SCALE + 24) // 25 + upper_correction
        for g, g_lo, g_hi in g_logs:
            first_m = max(1, 1 + (earliest_w - g_hi - L_hi) // lambda_hi)
            last_m = (latest_w0 - g_lo - L_lo) // lambda_lo
            for m in range(first_m, last_m + 1):
                first_envelope += 1
                w_lo = g_lo + L_lo + m * lambda_lo - log_correction
                w_hi = g_hi + L_hi + m * lambda_hi
                z0 = Fraction(n + 2, 4)
                target_lo = 1 / (z0 + 2000 * correction)
                target_hi = (1 + correction) / z0
                lower_axler = axler_polynomial(Fraction(SCALE, w_hi), Fraction(3, 10))
                upper_axler = axler_polynomial(Fraction(SCALE, w_lo), Fraction(53, 40))
                if lower_axler < target_hi and target_lo < upper_axler:
                    quartic.append(((n, g, m), exclude_model(n, g, m)))
    return first_envelope, quartic


def main():
    parser = argparse.ArgumentParser(description='Check the large triangular Vieta branches.')
    parser.add_argument('--max-n', type=int, default=MAX_N)
    args = parser.parse_args()
    assert args.max_n >= 122
    first_envelope, quartic = scan(args.max_n)
    print(f'n <= {args.max_n}; branch triples in first envelope: {first_envelope}')
    print(f'Branch triples in quartic envelope: {len(quartic)}')
    unresolved = []
    for (n, g, m), (B, t, U, source, side, margin) in quartic:
        print(f'n={n} g={g} m={m} B={B} t={t} U={U}')
        print(f'  bound={source} model_side={side} margin_at_least={scientific_lower(margin)}')
        if side == 0:
            unresolved.append((n, g, m))
    print(f'Unresolved branch triples: {len(unresolved)}')
    if args.max_n == MAX_N:
        assert [parameters for parameters, _ in quartic] == [(202, 83, 9)]
        assert not unresolved


if __name__ == '__main__':
    main()
