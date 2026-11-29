"""Find real canonical prime blocks with distinct prime factors of S and K."""

import argparse
import json
from bisect import bisect_right
from math import gcd, isqrt
from pathlib import Path

from verificar_media_do_intervalo_primo import midpoint_record, triangle


def sieve_through(limit):
    marks = bytearray(b"\x01") * (limit + 1)
    marks[:2] = b"\x00\x00"
    for p in range(2, isqrt(limit) + 1):
        if marks[p]:
            marks[p * p::p] = bytes((limit - p * p) // p + 1)
    return marks, [p for p in range(limit + 1) if marks[p]]


def prime_divisors_inside(n, primes, lower, upper):
    for q in primes:
        if q * q > n:
            break
        if n % q == 0:
            if lower < q <= upper:
                yield q
            while n % q == 0:
                n //= q
    if lower < n <= upper:
        yield n


def solutions(a, b, target, inverse):
    c0 = (target * inverse) % a
    e0, rem = divmod(target - b * c0, a)
    assert rem == 0
    return [(c0 + a * j, e0 - b * j) for j in range(e0 // b + 1)]


def event(a, b, N, l, reps, A, k, d):
    target = l * N
    brute = [(c, (target - b * c) // a) for c in range(target // b + 1)
             if (target - b * c) % a == 0]
    assert brute == reps
    offsets = []
    for c, e in reps:
        delta = d * b * c - 2 * l * A
        assert delta == 2 * l * k - d * a * e
        offset, rem = divmod(delta, a * b)
        assert rem == 0
        offsets.append(offset)
    return dict(l=l, target=target, denominator_divides=2 * l % d == 0,
                plain_bound=2 * l * max(A, k) < a * b,
                gcd_bound=2 * l * max(A, k) < a * b * gcd(d, 2 * l),
                representations=reps, signed_multiples=offsets)


def block_examples(limit):
    marks, primes = sieve_through(limit)
    prefix = [0]
    for p in primes:
        prefix.append(prefix[-1] + p)
    selected = {}
    B = 0
    pairs = 0
    for i, p in enumerate(primes, 1):
        Y = prefix[i]
        j = bisect_right(primes, B)
        while triangle(B) - prefix[j] < Y:
            B += 1
            j += marks[B]
        if j <= 1 or j >= i - 1:
            continue
        r, U = primes[j], prefix[j]
        row = midpoint_record(B, p, Y, U, i - j, r)
        if not row["hypotheses"] or Y == row["C_B"]:
            continue
        assert not marks[B] and row["C_B"] - B < Y < row["C_B"]
        A, k, d = (row[key] for key in ("A", "k", "d"))
        N = p + r
        first_denominator = d // gcd(d, 2)
        for b in prime_divisors_inside(A, primes, B, p):
            for a in prime_divisors_inside(k, primes, B, p):
                if a == b:
                    continue
                pairs += 1
                assert first_denominator > 1 and gcd(d, a * b) == 1
                inverse = pow(b, -1, a)
                last_plain = (a * b - 1) // (2 * max(A, k))
                # Above (a−1)(b−1) there are no gaps. One additional
                # denominator period ensures testing some non-dividing l.
                cap = (a * b) // N + first_denominator + 2
                first_rep = None
                first_wrong = None
                first_good = None
                strict_gain = None
                for l in range(1, cap + 1):
                    reps = solutions(a, b, l * N, inverse)
                    regular = 2 * l % d == 0
                    plain = l <= last_plain
                    extended = 2 * l * max(A, k) < a * b * gcd(d, 2 * l)
                    if extended:
                        assert len(reps) == int(regular)
                        if reps:
                            assert all(c > 0 and e > 0 for c, e in reps)
                    if regular:
                        expected = (2 * l * A // (d * b), 2 * l * k // (d * a))
                        assert expected in reps
                    if reps and first_rep is None:
                        first_rep = event(a, b, N, l, reps, A, k, d)
                    if reps and not regular and first_wrong is None:
                        assert not extended
                        first_wrong = event(a, b, N, l, reps, A, k, d)
                    if regular and first_good is None:
                        first_good = event(a, b, N, l, reps, A, k, d)
                    if extended and not plain and reps and strict_gain is None:
                        strict_gain = event(a, b, N, l, reps, A, k, d)
                record = dict(row, a=a, b=b, N=N, last_plain=last_plain,
                              search_cap=cap, first_representation=first_rep,
                              first_denominator_representation=first_good,
                              first_off_denominator_representation=first_wrong,
                              gcd_range_gain=strict_gain)
                assert first_wrong is not None
                if first_good["plain_bound"]:
                    selected.setdefault("first_denominator_inside_plain_bound", record)
                if strict_gain:
                    selected.setdefault("gcd_bound_beyond_plain_bound", record)
                if first_wrong["l"] < first_good["l"]:
                    selected.setdefault("off_denominator_precedes_first_denominator", record)
                selected.setdefault("any_real_pair_with_outside_counterexample", record)
    return pairs, selected


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", default=100_000, type=int)
    parser.add_argument("--output", type=Path,
                        default=Path(__file__).resolve().with_name("rigidez_da_media_controles.json"))
    args = parser.parse_args()
    pairs, selected = block_examples(args.limit)
    report = dict(limit=args.limit, distinct_factor_pairs=pairs, selected=selected)
    args.output.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(pairs, {name: row["p"] for name, row in selected.items()})


if __name__ == "__main__":
    main()
