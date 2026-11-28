"""Evaluate the two ternary forms in Yoshida's pi/3 test for an interval of primes."""

import argparse
import json
from array import array
from math import isqrt
from pathlib import Path


def squarefree_split_integers(limit):
    admissible = bytearray([1]) * (limit + 1)
    prime = bytearray([1]) * (limit + 1)
    for p in range(2, limit + 1):
        if not prime[p]:
            continue
        for n in range(p * p, limit + 1, p):
            prime[n] = 0
        step = p * p if p % 8 in (1, 7) else p
        for n in range(step, limit + 1, step):
            admissible[n] = 0
    return [n for n in range(1, limit + 1, 24) if admissible[n]]


def representation_counts(limit, coefficient):
    # The two forms are A*x^2 + B*(2*y+z)^2 + 12*z^2.
    a, b = coefficient
    counts = array("I", [0]) * (limit + 1)
    for z in range(isqrt(limit // 12) + 1):
        weight_z = 2 if z else 1
        for v in range(z % 2, isqrt((limit - 12 * z * z) // b) + 1, 2):
            part = b * v * v + 12 * z * z
            weight = weight_z * (2 if v else 1)
            counts[part] += weight
            for x in range(1, isqrt((limit - part) // a) + 1):
                counts[part + a * x * x] += 2 * weight
    return counts


def direct(n, a, b, c, e):
    # Indices in the original form; completing the square bounds z and y.
    result = 0
    for z in range(-isqrt(n // 12), isqrt(n // 12) + 1):
        bound = isqrt(n // b) + abs(z) + 2
        for y in range(-bound, bound + 1):
            r = n - (b*y*y + c*z*z + e*y*z)
            if r < 0 or r % a:
                continue
            x = isqrt(r // a)
            if a*x*x == r:
                result += 2 if x else 1
    return result


def norm_count(n):
    """Number of integer pairs x,y with x^2+3*y^2=n for positive odd n prime to 3."""
    count = 2
    q = 5
    while q * q <= n:
        exponent = 0
        while n % q == 0:
            exponent += 1
            n //= q
        if q % 3 == 2 and exponent % 2:
            return 0
        if q % 3 == 1:
            count *= exponent + 1
        q += 2 if q % 6 == 5 else 4
    if n == 1:
        return count
    return count * 2 if n % 3 == 1 else 0


def counts_from_norms(d):
    """Count complete square slices using factorization in the Eisenstein integers."""
    if d < 1 or d % 24 != 1:
        raise ValueError("the squarefree kernel must be positive and 1 modulo 24")
    counts = [norm_count(d), 0]
    for z in range(1, isqrt(d // 12) + 1):
        counts[z % 2] += 2 * norm_count(d - 12*z*z)
    return tuple(counts)


def prime_factors(n):
    result = []
    q = 2
    while q*q <= n:
        if n % q == 0:
            result.append(q)
            while n % q == 0:
                n //= q
        q = 3 if q == 2 else q + 2
    if n > 1:
        result.append(n)
    return result


def possible_allocations(d):
    # The first component is the squarefree part of the left outer term.
    allocations = [(1, 1)]
    primes = prime_factors(d)
    for q in primes:
        allocations = [(q*a,b) for a,b in allocations] + [(a,q*b) for a,b in allocations]
    return [
        (a,b) for a,b in allocations
        if a % 8 == b % 8 == 1 and all(
            pow(3 * (b if a % q == 0 else a), (q-1)//2, q) == 1 for q in primes
        )
    ]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=45000)
    parser.add_argument("--verify-all", action="store_true")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    first = representation_counts(args.limit, (1, 3))
    second = representation_counts(args.limit, (3, 1))
    admissible = squarefree_split_integers(args.limit)
    surviving = [n for n in admissible if first[n] == second[n]]
    orientations = {n: possible_allocations(n) for n in admissible}
    both = [n for n in surviving if orientations[n]]
    controls = set(admissible[:20] + surviving[:5] + ([44233] if args.limit >= 44233 else []))
    for n in admissible if args.verify_all else controls:
        assert first[n] == direct(n, 1, 12, 15, 12)
        assert second[n] == direct(n, 3, 4, 13, 4)
        assert counts_from_norms(n) == (first[n],second[n])
    print("locally admissible", len(admissible), "equal counts", len(surviving))
    print("admit a squareclass allocation", sum(bool(a) for a in orientations.values()), "pass both tests", len(both))
    print("first surviving kernels", [(n,first[n]) for n in surviving[:12]])
    print("smallest candidates", [(n,first[n],second[n]) for n in admissible[:15]])
    if args.limit >= 44233:
        assert 44233 == 89*7*71 and 44233 in surviving
        print("known solution", 44233, first[44233], second[44233])
    if args.limit >= 2329:
        d, x, y = 2329, -5202, 247962
        assert d == 17*137 and not orientations[d] and first[d] == second[d] == 64
        assert y*y == x*(x+d)*(x+4*d)
    # A genuine failed endpoint that passes the prime splitting and allocation tests.
    small_primes = [n for n in range(2, 62) if all(n % p for p in range(2, isqrt(n) + 1))]
    y = sum(small_primes)
    u = sum(p for p in small_primes if p <= 36)
    assert (y, u) == (501, 160)
    assert 35*36//2 - u < y <= 36*37//2 - u
    assert (8*(y-u)+1,8*(y+2*u)+1) == (2729,6569)
    assert prime_factors(2729) == [2729] and prime_factors(6569) == [6569]
    assert pow(2729 % 5,2,5) == pow(6569 % 5,2,5) == 1
    assert pow(10,(2729-1)//2,2729) == pow(-10,(6569-1)//2,6569) == 1
    d = 2729 * 6569
    assert (2729,6569) in possible_allocations(d)
    assert counts_from_norms(d) == (4560,4368)
    if args.verify_all:
        assert (direct(d,1,12,15,12),direct(d,3,4,13,4)) == (4560,4368)
    if args.output:
        data = {
            "limit": args.limit,
            "squarefree_split_kernels_one_mod_24": len(admissible),
            "equal_representation_counts": len(surviving),
            "unequal_representation_counts": len(admissible) - len(surviving),
            "checked_both_original_forms_for_every_entry": args.verify_all,
            "pass_allocation_and_equal_counts": len(both),
            "columns": ["squarefree_kernel", "first_form_count", "second_form_count", "number_of_ordered_allocations"],
            "rows": [[n,first[n],second[n],len(orientations[n])] for n in admissible],
        }
        args.output.write_text(json.dumps(data, separators=(",",":")) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
