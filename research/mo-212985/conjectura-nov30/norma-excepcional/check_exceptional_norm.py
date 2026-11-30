#!/usr/bin/env python3
"""Certify the log band and prime-power cofactor exclusion for V0 = 31."""

import argparse
from fractions import Fraction as Q
from math import factorial, gcd, isqrt
import json
from pathlib import Path


N = 24
COEFF = tuple(Q(factorial(j), 2**j) for j in range(N + 1))
K = Q(32, 31)
RHO_LO = Q("63.94541350")
RHO_HI = Q("63.94541396")
RESIDUAL_ERROR = Q("0.0000000054")
GRID = 10**20
COFACTOR_LIMIT = 8138


def ceil(x):
    return -(-x.numerator // x.denominator)


def exp_lower(x):
    term = total = Q(1)
    for i in range(1, 161):
        term *= x / i
        total += term
    return total


def log_unit_bounds(x):
    assert 1 <= x <= 2
    q = (x - 1) / (x + 1)
    n = 30
    r = 2 * sum(q**(2*j+1) / (2*j+1) for j in range(n))
    return r, r + 2 * q**(2*n+1) / ((2*n+1) * (1-q*q))


def log_bounds(x):
    x = Q(x)
    scale = 0
    while x > 2:
        x /= 2
        scale += 1
    lo, hi = log_unit_bounds(x)
    unit_lo, unit_hi = log_unit_bounds(Q(2))
    return lo + scale * unit_lo, hi + scale * unit_hi


def mass_model(z):
    v = Q(0)
    for term in reversed(COEFF[:N]):
        v = (v + term) / z
    return v


def reciprocal_model(z):
    return 1 / mass_model(z)


def inverse(y):
    lo, hi = Q(64), Q(70)
    assert reciprocal_model(lo) <= y <= reciprocal_model(hi)
    for _ in range(68):
        mid = (lo + hi) / 2
        if reciprocal_model(mid) < y:
            lo = mid
        else:
            hi = mid
    return lo, hi


def residual_bounds(rho):
    l0, l1 = inverse(rho + 1)
    m0, m1 = inverse(K * (rho + 1))
    d0, d1 = log_bounds(K * rho)
    return m0 - l1 - d1 / 2, m1 - l0 - d0 / 2


def check_analytic_margins():
    assert exp_lower(Q(157, 5)) > 10**13 and exp_lower(Q(64)) > 10**27
    assert Q(157, 5)**3 < 180**2 and Q(157, 5) < 6**2
    assert Q(4*180 + 8*6, 10**13) + Q(3*180, 31*10**13) < Q("0.000000001")
    coarse_error = Q("0.020000001")
    assert Q(64, 31) - log_bounds(K*63)[0]/2 < -coarse_error
    assert Q(66, 31) - log_bounds(K*65)[1]/2 > coarse_error

    # Uniform bounds on z**2 times the 24-term prime-mass error on [64,70].
    e45, e50, e60 = Q("1.11e-8"), Q("1.14e-9"), Q("1.24e-11")
    boundary = 4*64**2 / exp_lower(Q(38))
    truncation = 2*COEFF[N] / 64**(N-1)
    terminal_and_last_integral = 2*70*e60 * (1 + 1/(2-Q(1, 60)))
    previous = 2*64**2*e50 / ((2-Q(1, 50))*60*exp_lower(Q(8)))
    early = 2*64**2*e45 / ((2-Q(1, 45))*50*exp_lower(Q(28)))
    triangular_adjustment = 64 / exp_lower(Q(64))
    reciprocal_error = boundary + truncation + terminal_and_last_integral + previous + early + triangular_adjustment
    assert mass_model(Q(45)) < 1
    assert reciprocal_error < Q("2.65e-9")

    # The derivative differs from 1 by (z^2*(-F') - (zF)^2)/(zF)^2.
    square = [Q(0)] * (2*N-1)
    for i, ci in enumerate(COEFF[:N]):
        for j, cj in enumerate(COEFF[:N]):
            square[i+j] += ci*cj
    for i, ci in enumerate(COEFF[:N]):
        square[i] -= (i+1)*ci
    assert sum(abs(coefficient) / 64**i for i, coefficient in enumerate(square)) < Q(1, 1000)
    assert K/Q("1.001") - 1/Q("0.999") - Q(1, 126) > 0
    assert (2*Q("2.65e-9") + Q("3e-20"))/Q("0.999") + Q("1e-20") < RESIDUAL_ERROR
    assert residual_bounds(RHO_LO)[1] < Q("-5.6767e-9") < -RESIDUAL_ERROR
    assert residual_bounds(RHO_HI)[0] > Q("5.5660e-9") > RESIDUAL_ERROR


def sqrt_bounds(x):
    x = Q(x)
    k = isqrt(x.numerator * GRID**2 // x.denominator)
    return Q(k, GRID), Q(k+1, GRID)


def ratio_bounds(c):
    left = sqrt_bounds(RHO_LO)[0] + sqrt_bounds(RHO_LO+1)[0]
    right = sqrt_bounds(RHO_HI)[1] + sqrt_bounds(RHO_HI+1)[1]
    root_lo, root_hi = sqrt_bounds(62)
    return c * left / root_hi, c * right / root_lo


def enumerate_pairs(limit):
    pairs = []
    tested = 0
    for c in (1, 2, 31, 62):
        lo, hi = ratio_bounds(c)
        assert lo > 1
        for a0 in range(1, limit + 1, 2):
            start, stop = ceil(a0*lo), (a0*hi).__floor__()
            for b0 in range(start + (start % 2 == 0), stop + 1, 2):
                tested += 1
                a, b = c*a0*a0, (62//c)*b0*b0
                if gcd(a, b) == 1 and RHO_LO <= Q((b-a)**2, 248*a0*a0*b0*b0) <= RHO_HI:
                    pairs.append([c, a0, b0])
    return tested, pairs


def prime_power_divisors(n):
    assert n >= 1 and n % 2 == 1
    powers = []
    q = 3
    while q*q <= n:
        power = 1
        while n % q == 0:
            n //= q
            power *= q
        if power > 1:
            powers.append(power)
        q += 2
    if n > 1:
        powers.append(n)
    return powers


def describe_pair(pair):
    c, a0, b0 = pair
    a_powers, b_powers = prime_power_divisors(a0), prime_power_divisors(b0)
    top = max([1, *a_powers, *b_powers])
    return {
        "c": c,
        "a0": a0,
        "b0": b0,
        "a0_primary_factors": a_powers,
        "b0_primary_factors": b_powers,
        "smallest_cofactor": a0*b0 // top,
    }


def display_interval(lo, hi):
    digits = 12
    factor = 10**digits
    return [str(Q((lo*factor).__floor__(), factor)), str(Q(ceil(hi*factor), factor))]


def replay():
    check_analytic_margins()
    tested, pairs = enumerate_pairs(COFACTOR_LIMIT)
    descriptions = [describe_pair(pair) for pair in pairs]
    assert all(row["smallest_cofactor"] > COFACTOR_LIMIT for row in descriptions)
    next_tested, next_pairs = enumerate_pairs(COFACTOR_LIMIT+1)
    next_survivors = [describe_pair(pair) for pair in next_pairs]
    next_survivors = [row for row in next_survivors if row["smallest_cofactor"] <= COFACTOR_LIMIT+1]
    assert len(next_survivors) == 1 and next_survivors[0]["smallest_cofactor"] == COFACTOR_LIMIT+1
    model_error = Q("2.66e-9")
    low_log = inverse(RHO_LO + 1 - model_error)[0]
    high_log = inverse(RHO_HI + 1 + model_error)[1]
    return {
        "rho_interval": [str(RHO_LO), str(RHO_HI)],
        "log_B_interval": display_interval(low_log, high_log),
        "cofactor_excluded_through": COFACTOR_LIMIT,
        "candidate_pairs_before_coprimality": tested,
        "pairs_in_ratio_band": descriptions,
        "survivors": [],
        "first_survivor_after_cofactor_bound": next_survivors[0],
        "candidate_pairs_in_first_survivor_replay": next_tested,
    }


def main():
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--check", type=Path)
    args = parser.parse_args()
    result = replay()
    if args.check:
        assert result == json.loads(args.check.read_text(encoding="utf-8"))
    encoded = json.dumps(result, indent=2) + "\n"
    if args.output:
        args.output.write_text(encoded, encoding="utf-8")
    print(encoded, end="")


if __name__ == "__main__":
    main()
