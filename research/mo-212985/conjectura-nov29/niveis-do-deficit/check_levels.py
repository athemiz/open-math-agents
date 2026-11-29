"""Enumerate every positive integer deficit level through a lower cutoff."""

import argparse
from bisect import bisect_left
from collections import Counter
from itertools import accumulate
import json
from math import gcd, isqrt
from pathlib import Path


def sieve(stop):
    flags = bytearray(b"\x01") * (stop + 1)
    flags[:2] = bytes(2)
    for q in range(2, isqrt(stop) + 1):
        if flags[q]:
            flags[q*q::q] = bytes((stop - q*q) // q + 1)
    return flags


def check(stop):
    flags = sieve(6 * stop)
    primes = [q for q in range(2, len(flags)) if flags[q]]
    sums = list(accumulate(primes))
    lower = rank = last_level = 0
    kinds = Counter()
    exact = []
    rational = []
    modular = []
    initial = []
    direct = []
    for b in range(1, stop + 1):
        if flags[b]:
            continue
        lower += b
        rank += 1
        root = isqrt(8 * lower + 1)
        if root * root == 8 * lower + 1 and root % 2:
            i = bisect_left(sums, lower)
            assert i < len(sums)
            if sums[i] == lower:
                direct.append([b, (root - 1) // 2, primes[i], lower])
        final_level = (root - 1) // 2 - rank
        assert last_level <= final_level
        for k in range(last_level + 1, final_level + 1):
            prime_mass = b * (b + 1) // 2 - lower
            delta = 1 + 8 * (b * (b - rank - k) - prime_mass)
            assert delta > 0
            a0 = 2 * (lower - b * (k + rank)) + b * (2*b - 1)
            ceiling_mass = (a0 - isqrt(b*b*delta) + 1) // 2
            assert lower - b < ceiling_mass <= lower
            i = bisect_left(sums, ceiling_mass)
            assert 0 < i < len(sums)
            p = primes[i]
            a = a0 - 2 * sums[i]
            assert a <= 0 or a*a <= b*b*delta
            assert a + 2*p > 0 and (a + 2*p)**2 > b*b*delta
            assert gcd(p, b) == 1 and 0 < delta < p*p
            d = isqrt(delta)
            if (a*a - b*b*delta) % p == 0:
                modular.append([k, b, p, delta, d*d == delta])
            if d*d == delta:
                x = (2*b - 1 - d) // 2
                height = x * (x + 1) // 2
                assert height == lower == ceiling_mass and x == k + rank
                rational.append([k, b, x, p, sums[i] - height])
                if sums[i] == height:
                    kinds["integer"] += 1
                    exact.append([b, x, p, height])
                else:
                    assert 0 < sums[i] - height < p
                    kinds["rational_denominator_p"] += 1
            else:
                # Trace and norm of p(W - (i+1)) in the quadratic field.
                numerator = a*a - b*b*delta
                assert numerator % 4 == 0
                norm = numerator // 4
                assert a % p or norm % (p*p)
                if a % p == 0:
                    kinds["irrational_trace_divisible"] += 1
                elif norm % p == 0:
                    kinds["irrational_norm_divisible_only"] += 1
                else:
                    kinds["irrational_neither_divisible"] += 1
            if b < 16:
                initial.append([k, b, p, delta])
        last_level = final_level
    assert direct == exact and sum(kinds.values()) == last_level
    return dict(lower_cutoff=stop, levels=last_level, classes=dict(sorted(kinds.items())),
                initial=initial, rational_levels=rational, modular_survivors=modular, triples=exact)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run the verifier with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stop", type=int, default=1_000_000)
    parser.add_argument("--check", type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    record = check(args.stop)
    if args.check:
        assert record == json.loads(args.check.read_text(encoding="utf-8"))
    encoded = json.dumps(record, indent=2) + "\n"
    if args.output:
        args.output.write_text(encoded, encoding="utf-8")
    print(encoded)
