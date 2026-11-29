"""Outward rational enclosures for pairs with Δ(t-j)=1."""

import argparse
from collections import Counter
from functools import cache
import json
from fractions import Fraction as F
from math import ceil, floor, isqrt


SCALE = 10**24
TERMS = 26


def down(x):
    return F(floor(x * SCALE), SCALE)


def up(x):
    return F(ceil(x * SCALE), SCALE)


def log_reduced(x):
    assert 1 <= x <= 2
    z = (x - 1) / (x + 1)
    term = z
    series = F(0)
    for k in range(TERMS):
        series += term / (2 * k + 1)
        term *= z * z
    return down(2 * series), up(2 * (series + term / ((2 * TERMS + 1) * (1 - z * z))))


LOG2 = log_reduced(F(2))


@cache
def log_bounds(x):
    x = F(x)
    e = max(0, x.numerator.bit_length() - x.denominator.bit_length() - 1)
    reduced = x / 2**e
    while reduced > 2:
        reduced /= 2
        e += 1
    lo, hi = log_reduced(reduced)
    return lo + e * LOG2[0], hi + e * LOG2[1]


def sqrt_down(x):
    return F(isqrt(floor(x * SCALE**2)), SCALE)


def sqrt_up(x):
    return sqrt_down(x) + F(1, SCALE)


def axler(w_lo, w_hi):
    def polynomial(u, coefficient):
        return u * (1 + u * (F(1, 2) + u * (F(1, 2) + coefficient * u)))

    return (down(polynomial(1 / w_hi, F(3, 10))),
            up(polynomial(1 / w_lo, F(53, 40))))


def label_intervals(b_lo, b_hi, subdivisions):
    l_lo = log_bounds(b_lo)[0]
    l_hi = log_bounds(b_hi)[1]
    v_lo, v_hi = axler(l_lo, l_hi)
    c_lo = 1 + F(1, b_hi) - v_hi
    c_hi = 1 + F(1, b_lo) - v_lo
    t_lo = sqrt_down(c_lo)
    t_hi = sqrt_up(c_hi + F(1, 4 * b_lo**2)) + F(41, b_lo)
    lower_mean_max = 1 + F(160, b_lo)
    j_lo = ceil(t_lo / (lower_mean_max - t_lo))
    j_hi = floor(t_hi / (1 - t_hi))

    p_lo, p_hi = F(5), F(7)
    for _ in range(subdivisions):
        w_lo = l_lo + log_bounds(p_lo)[0]
        w_hi = l_hi + log_bounds(p_hi)[1]
        u_lo, u_hi = axler(w_lo, w_hi)
        p_lo = max(p_lo, sqrt_down(c_lo / u_hi))
        p_hi = min(p_hi, sqrt_up(c_hi / u_lo))

    q_lo = p_lo / lower_mean_max
    q_hi = p_hi * (1 + 1 / (25 * w_lo**2))**16
    labels = []
    for j in range(max(1, j_lo), min(80, j_hi) + 1):
        for k in range(max(1, ceil(j / q_hi)), min(16, floor(j / q_lo)) + 1):
            labels.append((j, k))
    return labels


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--first', type=int, default=36_000_000_000_000)
    parser.add_argument('--last', type=int, default=10**16)
    parser.add_argument('--denominator', type=int, default=500)
    parser.add_argument('--output')
    args = parser.parse_args()
    assert 36_000_000_000_000 <= args.first < args.last <= 10**16
    assert args.denominator >= 1
    assert 31 < log_bounds(36_000_000_000_000)[0]
    assert 32 < log_bounds(5 * 36_000_000_000_000)[0]
    assert log_bounds(2 * 10**16)[1] < 38
    assert log_bounds(7 * 10**16)[1] < 39
    assert 25 * axler(F(32), F(32))[1] < 1 - axler(F(31), F(31))[1]
    assert F(49, 39) > 1 + F(1, 36_000_000_000_000)
    assert F(1, 38) - F(1, 36_000_000_000_000) > 1 - F(79, 80)**2 + F(1, 4 * (36_000_000_000_000)**2)
    assert F(79, 80) + F(1, 2 * 36_000_000_000_000) < F(81, 82)
    assert 80 * (1 + F(160, 36_000_000_000_000)) < 5 * 17

    b = args.first
    cells = 0
    pre_parity = Counter()
    remaining = []
    while b < args.last:
        end = min(args.last, b + max(1, b // args.denominator))
        for j, k in label_intervals(b, end, 3):
            pre_parity[j, k] += 1
            w = j + 1
            if w % 2 or (w // 2) % 2 == k % 2:
                remaining.append((b, end, j, k))
        b = end
        cells += 1

    report = {'first': args.first, 'last': args.last, 'cells': cells,
              'labels_before_parity': [[j, k, n] for (j, k), n in sorted(pre_parity.items())],
              'remaining': remaining}
    result = json.dumps(report, indent=2) + '\n'
    if args.output:
        with open(args.output, 'w', encoding='utf-8', newline='\n') as out:
            out.write(result)
    else:
        print(result, end='')


if __name__ == '__main__':
    main()
