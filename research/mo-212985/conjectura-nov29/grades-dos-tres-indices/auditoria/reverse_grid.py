"""Audit the 8000-direction grid by enumerating (s, a) before b."""

import argparse
from collections import Counter
from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR, localcontext
from fractions import Fraction as F
from functools import cache
import json
from math import gcd, isqrt
from pathlib import Path
import sys


HERE = Path(__file__).resolve().parent
STUDIES = HERE.parents[1]
OLD = STUDIES / 'escala-do-complemento'
sys.path[:0] = [str(OLD / 'auditoria'), str(OLD)]

from check_scales import error as refined_error
from refine_remainder import bounded_error
from reverse_centers import AXLER_HI, AXLER_LO, GRID, inverse_enclosure, ln_grid


LIMIT = 8_000
EPSILON = F(1, 10**8)
TAU = EPSILON / (1 - 2 * EPSILON)
ETA = F(1, 10**13)
RATIO_ERROR = F(1, 10**4)
LOG_ERROR = F(4, 125)
CUTOFF_B = 47_175_000_000_000
CUTOFF_P = 265_393_791_432_226
LOG_B = F(ln_grid(CUTOFF_B)[0], GRID)
LOG_P = F(ln_grid(CUTOFF_P)[0], GRID)


def certify_coarse_constants():
    relative = TAU / 57
    assert relative < F(1, 10)
    assert 3 * relative * F(LIMIT, 57) ** 2 < RATIO_ERROR
    relative_lower_ratio = (
        2 * TAU + (3 + relative + 2 * TAU) * relative
    ) / ((1 - 2 * TAU) * (1 - relative))
    assert relative_lower_ratio < 3 * TAU
    assert (LIMIT // 5 + 1) * 3 * TAU < RATIO_ERROR
    assert (AXLER_HI - AXLER_LO) + 2 * RATIO_ERROR + 2 * relative + ETA < LOG_ERROR
    assert F(5, 2) ** 10 > LIMIT
    assert 58 - 117 * TAU > 57


@cache
def log_rational(value):
    top_low, top_high = ln_grid(value.numerator)
    bottom_low, bottom_high = ln_grid(value.denominator)
    return F(top_low - bottom_high, GRID), F(top_high - bottom_low, GRID)


def logarithm_window(share_min, share_max, frontier, error_bound):
    low = max(frontier, 1 / share_max + AXLER_LO)
    high = 1 / share_min + AXLER_HI
    if low > high:
        return None
    middle = (share_min + share_max) / 2
    deviation = (share_max - share_min) / 2 + error_bound(low, high)
    return inverse_enclosure(middle, low, high, deviation)


def real_windows(a, b, s, error_bound):
    slip = (b - a) * TAU
    al, ah = a - slip, a + slip
    bl, bh = b - slip, b + slip
    prime = logarithm_window((al / s) ** 2, (ah / s) ** 2, LOG_P, error_bound)
    if prime is None:
        return None
    lower = logarithm_window(1 - (ah / bl) ** 2, 1 - (al / bh) ** 2, LOG_B, error_bound)
    if lower is None:
        return None
    gap_low = log_rational(s / bh)[0]
    gap_high = log_rational(s / bl)[1] + ETA
    shared = max(lower[0], prime[0] - gap_high), min(lower[1], prime[1] - gap_low)
    return shared if shared[0] <= shared[1] else None


def reverse_candidates():
    counts = Counter()
    candidates = []
    cutoff_grid = ((LOG_P - AXLER_HI - RATIO_ERROR) * GRID).__floor__()
    slack = int(LOG_ERROR * GRID)
    for s in range(286, LIMIT + 1):
        s2 = s * s
        log_s_lo, log_s_hi = ln_grid(s)
        for a in range(57, (s - 1) // 5 + 1):
            counts['sa'] += 1
            a2 = a * a
            if s2 * GRID < cutoff_grid * a2:
                continue
            # Invert R_p - 11 < R_b < R_p + 1. The lower and upper
            # constraints on b^2 are strict, with positive denominators.
            b_first = max(a + 1, isqrt(a2 * (s2 + a2) // s2) + 1)
            b_last = min(a + a // 57, isqrt((a2 * (s2 - 11 * a2) - 1) // (s2 - 12 * a2)))
            for b in range(b_first, b_last + 1):
                if gcd(gcd(a, b), s) != 1:
                    continue
                counts['primitive_b'] += 1
                b2 = b * b
                top = s2 * (b2 - a2) - b2 * a2
                bottom = a2 * (b2 - a2)
                log_b_lo, log_b_hi = ln_grid(b)
                if top * GRID < (log_s_lo - log_b_hi - slack) * bottom:
                    continue
                if top * GRID > (log_s_hi - log_b_lo + slack) * bottom:
                    continue
                counts['coarse_log'] += 1
                candidates.append((a, b, s))
    return counts, candidates


def enclose_integer_window(log_window):
    with localcontext() as context:
        context.prec = 65
        context.rounding = ROUND_FLOOR
        low = (Decimal(log_window[0].numerator) / Decimal(log_window[0].denominator)).exp().next_minus()
        context.rounding = ROUND_CEILING
        high = (Decimal(log_window[1].numerator) / Decimal(log_window[1].denominator)).exp().next_plus()
    return low.__floor__() - 1, high.__ceil__()


def key(row):
    return tuple(row[name] for name in ('a', 'b', 's'))


def audit(reference, windows):
    certify_coarse_constants()
    counts, candidates = reverse_candidates()
    first = {
        item: enclosure for item in candidates
        if (enclosure := real_windows(*item, bounded_error)) is not None
    }
    counts['bounded_error_survivors'] = len(first)
    expected = {key(row) for row in reference['survivors']}
    assert expected <= first.keys(), sorted(expected - first.keys())
    original_windows = {key(row): row for row in windows['windows']}
    survivors = []
    for item, bounded in sorted(first.items(), key=lambda pair: (pair[0][2], pair[0][0], pair[0][1])):
        sharp = real_windows(*item, refined_error)
        if sharp is None:
            continue
        log_window = max(bounded[0], sharp[0]), min(bounded[1], sharp[1])
        if log_window[0] > log_window[1]:
            continue
        assert item in expected, ('extra direction', item)
        row = original_windows[item]
        left, right = enclose_integer_window(log_window)
        assert row['left_exclusive'] <= left <= right <= row['right_inclusive'], (item, left, right)
        assert row['lower_hits'] == []
        a, b, s = item
        survivors.append(dict(a=a, b=b, s=s, left_exclusive=left, right_inclusive=right,
                              checked_left_exclusive=row['left_exclusive'],
                              checked_right_inclusive=row['right_inclusive']))
    assert {key(row) for row in survivors} == expected
    counts['refined_survivors'] = len(survivors)
    return dict(limit=LIMIT, epsilon=str(EPSILON), counts=dict(counts), survivors=survivors)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--reference', type=Path, default=HERE.parent / 'directions.json')
    parser.add_argument('--windows', type=Path, default=HERE.parent / 'windows.json')
    parser.add_argument('--out', type=Path)
    options = parser.parse_args()
    reference = json.loads(options.reference.read_bytes())
    windows = json.loads(options.windows.read_bytes())
    for record in (reference, windows):
        assert (record['limit'], record['epsilon']) == (LIMIT, str(EPSILON))
    report = audit(reference, windows)
    raw = json.dumps(report, indent=2) + '\n'
    if options.out:
        options.out.write_text(raw, encoding='utf-8', newline='\n')
    print(raw, end='')


if __name__ == '__main__':
    main()
