#!/usr/bin/env python3
"""Count admissible center pairs and test small pairs by continued fractions."""

import argparse
from fractions import Fraction
from math import gcd, isqrt

from check_common_divisor_support import RATIO_HI, RATIO_LO
from check_exceptional_norm import exp_lower, ratio_bounds


L_LO = Fraction("65.449323814751")
L_HI = Fraction("65.449324280044")
B_LO = 2656318684147 * 10**16
B_HI = 2656319920115 * 10**16
C_VALUES = (1, 2, 31, 62)


def ceil(value):
    return -(-value.numerator // value.denominator)


def strict_floor(value):
    return ceil(value) - 1


def exp_upper(value):
    first_omitted = Fraction(1)
    for i in range(1, 162):
        first_omitted *= value / i
    return exp_lower(value) + first_omitted / (1 - value / 162)


def progressions(c, p_max):
    e, f = int(c % 2 == 0), int(c % 31 == 0)
    coeff_p = 2**e * 31**(1 - f)
    coeff_q = 62 // coeff_p
    slope = 2320 * coeff_p - 9 * coeff_q
    modulus = 72 * coeff_q
    common = gcd(2 * slope, modulus)
    step = modulus // common
    inverse = pow(2 * slope // common, -1, step)
    label_lo = 2320 - 9 * RATIO_HI
    label_hi = 2320 - 9 * RATIO_LO
    for label in range(1, strict_floor(label_hi * p_max) + 1):
        if (label - slope) % common:
            continue
        u_lo = int(label / (label_hi * coeff_p)) + 1
        u_hi = min(p_max // coeff_p, strict_floor(label / (label_lo * coeff_p)))
        n_lo, n_hi = u_lo // 2, (u_hi - 1) // 2
        residue = ((label - slope) // common * inverse) % step
        start = n_lo + (residue - n_lo) % step
        if start <= n_hi:
            yield coeff_p, label, range(start, n_hi + 1, step)


def ceil_sqrt(value):
    root = isqrt(value.numerator // value.denominator)
    return root + (root**2 < value)


def pell_solutions(c, p, q, beta_lo, beta_hi):
    # Here p and q are center factors, not prime endpoints.
    d = p * q // 62
    scaled = 31**2 * d
    root = isqrt(scaled)
    if root**2 == scaled:
        return
    coeff_p = (2 if c % 2 == 0 else 1) * (1 if c % 31 == 0 else 31)
    d1 = p // coeff_p
    # alpha = sqrt(scaled) / denominator and denominator divides scaled.
    shift, denominator = 0, d1 if c % 31 == 0 else 31**2 * d1
    a_lo = ceil_sqrt(Fraction(2 * B_LO + 1, p + q) / beta_hi)
    upper_square = Fraction(2 * B_HI + 1, p + q) / beta_lo
    a_hi = isqrt(upper_square.numerator // upper_square.denominator)
    num_old, num = 0, 1
    den_old, den = 1, 0
    while True:
        quotient = (root + shift) // denominator
        num_old, num = num, quotient * num + num_old
        den_old, den = den, quotient * den + den_old
        if den > a_hi:
            return
        if den >= a_lo and den % 2 and num % 2:
            determinant = c * q * den**2 - (62 // c) * p * num**2
            if abs(determinant) == 16 and gcd(d, den * num) == 1:
                b = (den * num * (p + q) - 1) // 2
                if B_LO <= b <= B_HI:
                    yield [c, p, q, den, num, determinant, b]
        shift = quotient * denominator - shift
        denominator = (scaled - shift**2) // denominator


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("p_max", type=int)
    parser.add_argument("--pilot", action="store_true")
    args = parser.parse_args()
    assert exp_lower(L_LO) > B_LO and exp_upper(L_HI) < B_HI
    assert (2 * B_HI + 1) / ((1 + RATIO_LO) * ratio_bounds(1)[0]) < 1007 * 10**23
    counts = {}
    survivors = []
    for c in C_VALUES:
        count = primitive = 0
        beta_lo, beta_hi = ratio_bounds(c)
        for coeff_p, label, indices in progressions(c, args.p_max):
            count += len(indices)
            if not args.pilot:
                continue
            for index in indices:
                p = coeff_p * (2 * index + 1)
                q = (2320 * p - label) // 9
                if gcd(p, q) == 1:
                    primitive += 1
                    survivors.extend(pell_solutions(c, p, q, beta_lo, beta_hi))
        counts[c] = count
        print(f"{c=}: {count=}" + (f", {primitive=}" if args.pilot else ""))
    print(f"total={sum(counts.values())}")
    if args.pilot:
        print(f"survivors={survivors}")


if __name__ == "__main__":
    main()
