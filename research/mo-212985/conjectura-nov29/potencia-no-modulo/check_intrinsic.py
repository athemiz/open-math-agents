"""Check the intrinsic square divisor and the upper crossing on actual prefixes."""

from bisect import bisect_left
from itertools import accumulate
import json
from math import gcd, isqrt
from pathlib import Path


HERE = Path(__file__).resolve().parent


def triangle(n):
    return n * (n + 1) // 2


def square(n):
    return isqrt(n) ** 2 == n


def check_cutoffs(limit):
    size = 8 * limit
    sieve = bytearray([1]) * (size + 1)
    sieve[:2] = bytes(2)
    for p in range(2, isqrt(size) + 1):
        if sieve[p]:
            sieve[p*p::p] = bytes((size - p*p) // p + 1)
    primes = [p for p, flag in enumerate(sieve) if flag]
    sums = list(accumulate(primes))
    assert sums[-1] > triangle(limit)
    mass = 0
    tested = nonsquare = wide = wide_square = upper_hits = 0
    examples = []
    for b in range(1, limit + 1):
        if sieve[b]:
            mass += b
            continue
        y = triangle(b) - mass
        disc = 8 * y + 1
        divisor = gcd(mass, (2*b + 1)**2)
        assert divisor == gcd(mass, disc) == gcd(disc, (2*b + 1)**2)
        tested += 1
        if not square(divisor):
            nonsquare += 1
            assert not square(disc)
        if square(disc):
            t = (isqrt(disc) - 1) // 2
            assert divisor == gcd(b-t, b+t+1)**2 == gcd(2*b+1, 2*t+1)**2
        i = bisect_left(sums, y)
        p = primes[i]
        if divisor > p:
            before = sums[i-1] if i else 0
            assert before < y <= sums[i]
            assert ((8*sums[i]+1) % divisor == 0) == (sums[i] == y)
            assert (8*before + 1) % divisor != 0
            wide += 1
            wide_square += square(divisor)
            upper_hits += sums[i] == y
            if len(examples) < 5:
                examples.append((b, y, divisor, p))
    return dict(cutoffs=tested, nonsquare_divisor=nonsquare, divisor_above_prime=wide,
                square_divisor_above_prime=wide_square, equalities_among_wide=upper_hits,
                first_wide_examples=examples)


def check_catalogs():
    data = json.loads((HERE.parent / "intersecoes-distantes/certificate.json").read_bytes())
    rows = [(hit["b"], hit["y"]) for hit in data["baseline"]["hits"]]
    for section in ("low_chunks", "bridge_chunks", "tail_chunks"):
        for part in data[section]:
            rows.extend((hit["b"], hit["P"]) for hit in part["matches"])
    pairs = sorted(set(rows))
    assert len(pairs) == 13
    rejected = []
    for b, y in pairs:
        divisor = gcd(triangle(b)-y, 8*y+1)
        if not square(divisor):
            rejected.append((y, divisor))
            assert not square(8*y+1)
    rows = json.loads((HERE.parents[1] / "cobertura_36t.json").read_bytes())
    cases = rows["all_triangular_nonprime_pairs"]
    large_gcd = []
    for row in cases:
        b, t = row["Endpoint"], row["Index"]
        mass = triangle(b)-triangle(t)
        divisor = gcd(mass, (2*b+1)**2)
        assert divisor == gcd(b-t, b+t+1)**2 == gcd(mass, (2*t+1)**2)
        if mass and divisor > 1:
            large_gcd.append((b, divisor))
    return dict(catalog_pairs=len(pairs), rejected=rejected, lower_meetings=len(cases),
                nontrivial_divisors=large_gcd)


if __name__ == "__main__":
    print(json.dumps(dict(small=check_cutoffs(1_000_000), catalogs=check_catalogs()),
                     indent=2))
