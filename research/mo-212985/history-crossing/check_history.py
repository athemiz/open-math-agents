"""Check two previous prime prefixes against the targets in the archived lower search."""

from argparse import ArgumentParser
from collections import Counter
from math import isqrt
from pathlib import Path
import json
import subprocess


def primes_through(limit):
    flags = bytearray([1]) * (limit + 1)
    flags[:2] = bytes(2)
    for d in range(2, isqrt(limit) + 1):
        if flags[d]:
            start = d * d
            flags[start::d] = bytes((limit - start) // d + 1)
    return [n for n in range(2, limit + 1) if flags[n]]


def is_prime(n, trial):
    if n < 2:
        return False
    for q in trial:
        if q * q > n:
            break
        if n % q == 0:
            return False
    return True


def previous_prime(p, trial):
    return next(n for n in range(p - 1, 1, -1) if is_prime(n, trial))


def precursors(y, p, r):
    assert y >= p + r
    return [8 * (y - p - r) + 1, 8 * (y - p) + 1]


def symbol(n, q):
    result = pow(n, (q - 1) // 2, q)
    assert result in (0, 1, q - 1)
    return -1 if result == q - 1 else result


def earlier_target_with_same_class(value, p):
    """Find the nearest earlier target in this jump with the same single square class."""
    # 8e = d(u²-v²) with u,v positive odd and d squarefree.
    # If 0 < e < p, then d(value-8p) < 4p².
    if value <= 8 * p:
        candidates = range(1, p)
        return next((e for e in candidates if value > 8 * e and
                     isqrt(value * (value - 8 * e)) ** 2 == value * (value - 8 * e)), None)
    limit = 4 * p * p // (value - 8 * p)
    for d in range(1, limit + 1, 8):
        if value % d != 0:
            continue
        u = isqrt(value // d)
        if d * u * u == value and u >= 3:
            displacement = d * (u - 1) // 2
            if 0 < displacement < p:
                return displacement
    return None


def controls(data, trial, exe):
    checks = []
    for row in data["all_triangular_nonprime_pairs"]:
        y, t, b, p = int(row["Sum"]), row["Index"], row["Endpoint"], row["UpperPrime"]
        assert y == t * (t + 1) // 2
        if p < 5:
            assert (t, b, y) == (1, 1, 1)
            continue
        assert is_prime(p, trial)
        r = previous_prime(p, trial)
        predicted = precursors(y, p, r)
        true_far = y + int(row["Above"]) - p - r
        if exe:
            verified = int(subprocess.check_output([str(exe), str(r - 1), "--deleglise_rivat", "-t1"]))
            assert verified == true_far
        actual = [8 * true_far + 1, 8 * (true_far + r) + 1]
        products = [a * b_ for a, b_ in zip(actual, predicted)]
        square = [isqrt(h) ** 2 == h for h in products]
        assert all(square) == (int(row["Above"]) == 0) == (y == 28)
        evidence = []
        counts = [0, 0]
        for q in trial:
            if q > 257:
                break
            if q == 2:
                continue
            for side, (a, b_) in enumerate(zip(actual, predicted)):
                actual_sign, proposed_sign = symbol(a, q), symbol(b_, q)
                if actual_sign * proposed_sign == -1:
                    counts[side] += 1
                    if not any(w["side"] == side for w in evidence):
                        evidence.append(dict(side=side, prime=q, actual=actual_sign, predicted=proposed_sign))
        assert all((n == 0) == ok for n, ok in zip(counts, square))
        checks.append(dict(b=b, t=t, target=y, terminal=p, previous=r, preceding_sum=true_far,
                           predicted=predicted, actual=actual, square_products=square,
                           first_single_coordinate_repeats=[earlier_target_with_same_class(a, p) for a in actual],
                           witnesses=evidence, opposite_sign_counts_through_257=counts))
    return checks


def squarefree(n, trial):
    result = 1
    for d in trial:
        if d * d > n:
            break
        odd = False
        while n % d == 0:
            n //= d
            odd = not odd
        if odd:
            result *= d
    return result * n


def full_gap(p, trial):
    r = previous_prime(p, trial)
    s = sum(q for q in trial if q <= p)
    signatures = [tuple(squarefree(v, trial) for v in precursors(y, p, r)) for y in range(s-p+1, s+1)]
    assert len(set(signatures)) == len(signatures) == p
    largest = [max(Counter(pair[j] for pair in signatures).values()) for j in (0, 1)]
    assert min(largest) > 1
    return dict(terminal=p, previous=r, first_target=s-p+1, last_target=s, distinct_pairs=p,
                largest_single_coordinate_multiplicities=largest)


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("lower_data", type=Path)
    cli.add_argument("--primesum", type=Path)
    cli.add_argument("--output", type=Path)
    args = cli.parse_args()
    data = json.loads(args.lower_data.read_bytes())
    trial = primes_through(max(8000, isqrt(max(x["UpperPrime"] for x in data["all_triangular_nonprime_pairs"]))))
    checks = controls(data, trial, args.primesum.resolve() if args.primesum else None)
    gaps = [full_gap(p, trial) for p in (1009, 7919)]
    result = dict(controls=checks, whole_jumps=gaps)
    if args.output:
        args.output.write_text(json.dumps(result, indent=2) + "\n", encoding="utf8")
    print(f"{len(checks)} lower targets; {sum(1 for row in checks if all(row['square_products']))} exact match.")
    print(f"Distinct pairs in both full prime jumps: {sum(g['distinct_pairs'] for g in gaps)}.")


if __name__ == "__main__":
    main()
