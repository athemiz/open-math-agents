"""Check the exact lower-prime and translated-prefix criteria on real cutoffs."""

import json
from argparse import ArgumentParser
from math import isqrt
from pathlib import Path


def triangle(x):
    return x * (x + 1) // 2


def sieve(limit):
    marks = bytearray(b"\x01") * (limit + 1)
    marks[:2] = b"\x00\x00"
    for q in range(2, isqrt(limit) + 1):
        if marks[q]:
            marks[q * q::q] = bytes((limit - q * q) // q + 1)
    return [q for q, prime in enumerate(marks) if prime]


def factors(n, primes):
    decomposition = []
    for q in primes:
        if q * q > n:
            break
        e = 0
        while n % q == 0:
            n //= q
            e += 1
        if e:
            decomposition.append((q, e))
    if n > 1:
        decomposition.append((n, 1))
    return decomposition


def divisors(n, primes):
    result = [1]
    for q, e in factors(n, primes):
        result = [a * q**i for i in range(e + 1) for a in result]
    return result


def prime(n, primes):
    if n < 2:
        return False
    for q in primes:
        if q * q > n:
            return True
        if n % q == 0:
            return n == q
    return True  # the input primes extend through isqrt(n)


def square(y):
    return isqrt(y) ** 2 == y


def self_dividing_cutoffs(limit):
    primes = sieve(limit + 4096)
    assert primes[-1] >= limit
    U = 0
    controls = []
    count = 0
    for q, next_q in zip(primes, primes[1:]):
        if q >= limit:
            break
        U += q
        count += 1
        if q < 5 or U % q:
            continue
        assert next_q < 2 * q
        a = U // q
        candidate = []
        if a % 2:
            candidate.append((2, q + (a - 1) // 2))
        if a % 3 == 0:
            candidate.append((3, (3 * q + 2 * (a // 3) - 1) // 2))
        predicted = sorted(B for _, B in candidate if q <= B < next_q)
        direct = [B for B in range(q, next_q) if square(8 * (triangle(B) - U) + 1)]
        assert direct == predicted
        controls.append(dict(q=q, next_q=next_q, P_q=U, quotient=a,
                             possible_indices=candidate, actual_triangular_cutoffs=direct))
    return count, controls


def alternate_pairs(B, t, primes):
    h, J = B - t, B + t + 1
    if h <= 0 or 4 * h > B:
        return None
    Y, U = triangle(t), h * J // 2
    small = divisors(h, primes)
    all_factors = {u * v for u in small for v in divisors(J, primes)}
    predictions = {}
    for u in small:
        if u >= h or h // u % 2 != 1:
            continue
        v = h // u
        for q in (J - u, J + u):
            if prime(q, primes):
                predictions[q] = ((v * J - u - 1) // 2, (v * J + u - 1) // 2)

    actual = {}
    different_pairs = 0
    for a in all_factors:
        b = h * J // a
        assert a * b == h * J
        if a == h or a >= b or (a + b) % 2 == 0:
            continue
        different_pairs += 1
        x, z = (b - a - 1) // 2, (b + a - 1) // 2
        delta = triangle(x) - Y
        assert triangle(z) - triangle(B) == delta and delta != 0
        # A prime q > B has to divide the difference of squares at at
        # least one of the candidate half-differences in the four signs.
        # Each value is less than 3B, so its possible divisor is itself or half.
        for v in (abs(a - h), a + h, abs(a - J), a + J):
            assert 0 < v < 3 * B
            for scale in (1, 2):
                q, remainder = divmod(v, scale)
                if not remainder and q > B and delta % q == 0 and prime(q, primes):
                    assert q not in actual or actual[q] == (x, z)
                    actual[q] = (x, z)
    assert actual == predictions

    first = B + 1
    while not prime(first, primes):
        first += 1
    assert first not in actual
    return dict(B=B, t=t, Y=Y, U=U, h=h, J=J, first_prime_after=first,
                different_pairs_tested=different_pairs,
                exceptional_q_and_pairs=sorted(actual.items()))


def main():
    here = Path(__file__).resolve().parent
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--coverage", type=Path, default=here / "cobertura_36t.json")
    cli.add_argument("--output", type=Path, default=here / "isolated_arithmetic_checks.json")
    args = cli.parse_args()
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    coverage = args.coverage
    source = json.loads(coverage.read_text(encoding="utf-8"))["all_triangular_nonprime_pairs"]
    primes = sieve(isqrt(4 * max(row["Endpoint"] for row in source)) + 1)
    rows = []
    for old in source:
        row = alternate_pairs(old["Endpoint"], old["Index"], primes)
        if row is None:
            continue
        assert row["Y"] == int(old["Sum"])
        row["first_upper_prime_reaching_Y"] = old["UpperPrime"]
        row["upper_excess"] = old["Above"]
        rows.append(row)
    limit = 6_034_256
    count, self_dividing = self_dividing_cutoffs(limit)
    result = dict(source=coverage.name, total_lower_anchors=len(source),
                  eligible_lower_anchors=len(rows), eligible_rows=rows,
                  self_dividing_prime_upper_exclusive=limit,
                  prefix_primes_scanned=count, self_dividing_controls=self_dividing)
    output = args.output
    output.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    witness_counts = [(row["B"], len(row["exceptional_q_and_pairs"])) for row in rows]
    print(witness_counts)
    print(self_dividing)


if __name__ == "__main__":
    main()
