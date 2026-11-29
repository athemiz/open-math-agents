"""Certify sharper height cutoffs for a smaller odd prime below 2^23."""

from collections import Counter
from decimal import Decimal, localcontext
import json
from math import isqrt


SCALE = 10**70
INITIAL_ABSOLUTE_N = 10**17
BASE_LIMIT = 1 << 23


def odd_primes(limit):
    flags = bytearray(b"\1") * (limit + 1)
    flags[0:2] = b"\0\0"
    for p in range(2, isqrt(limit) + 1):
        if flags[p]:
            flags[p * p : limit + 1 : p] = b"\0" * ((limit - p * p) // p + 1)
    return (p for p in range(3, limit + 1, 2) if flags[p])


def convergents(numerator, denominator):
    p_older, p_old = 0, 1
    q_older, q_old = 1, 0
    while denominator:
        quotient, rest = divmod(numerator, denominator)
        p = quotient * p_old + p_older
        q = quotient * q_old + q_older
        yield p, q
        p_older, p_old = p_old, p
        q_older, q_old = q_old, q
        numerator, denominator = denominator, rest


def separation_witness(dyadic_numerator, fractions, n_limit):
    for p, q in fractions:
        if q <= n_limit:
            continue
        error_numerator = abs(q * dyadic_numerator - p * SCALE) + 2 * q
        if 2 * n_limit * error_numerator < SCALE:
            return q
    raise ArithmeticError("No certified separation from the computed convergents.")


def height_cutoff(numerator, fractions, base_min_bits, twice_n_slope):
    n_limit = INITIAL_ABSOLUTE_N
    previous_cutoff = None
    while True:
        denominator = separation_witness(numerator, fractions, n_limit)
        cutoff = 18
        while 46 * denominator * cutoff >= base_min_bits * (1 << (cutoff // 2)):
            cutoff += 2
        if previous_cutoff is not None and cutoff >= previous_cutoff:
            return previous_cutoff
        previous_cutoff = cutoff
        n_limit = twice_n_slope * cutoff // (2 * base_min_bits)


def cutoffs():
    with localcontext() as context:
        context.prec = 80
        log_two = Decimal(2).ln()
        for prime in odd_primes(BASE_LIMIT):
            numerator = int((log_two / Decimal(prime).ln()) * SCALE)
            fractions = tuple(convergents(numerator, SCALE))
            base_min_bits = max(2, prime.bit_length() - 1)
            for h, slope in ((1, 9), (2, 21)):
                yield prime, h, height_cutoff(numerator, fractions, base_min_bits, slope)


def replay():
    histograms = {1: Counter(), 2: Counter()}
    for _, h, cutoff in cutoffs():
        histograms[h][cutoff] += 1
    return {h: dict(sorted(histogram.items())) for h, histogram in histograms.items()}


if __name__ == "__main__":
    print(json.dumps(replay(), indent=2))
