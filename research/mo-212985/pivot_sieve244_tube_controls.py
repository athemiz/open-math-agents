"""Independent finite controls for the sparse lower-rank search."""

from bisect import bisect_right
from itertools import accumulate
from math import isqrt
from random import Random

from pivot_sieve244_tube import candidate_ranks, floor_sum, search, triangle


def sieve(limit):
    flags = bytearray([1]) * (limit + 1)
    flags[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if flags[p]:
            flags[p * p : limit + 1 : p] = bytes((limit - p * p) // p + 1)
    return flags


def test_small():
    random = Random(244)
    for _ in range(4000):
        n = random.randrange(100)
        modulus = random.randrange(1, 100)
        step = random.randrange(200)
        start = random.randrange(200)
        assert floor_sum(n, modulus, step, start) == sum(
            (step * k + start) // modulus for k in range(n)
        )

    flags = sieve(100_000)
    primes = [p for p in range(2, len(flags)) if flags[p]]
    prefix = [0, *accumulate(primes)]

    def count(b):
        assert 0 <= b < len(flags)
        return bisect_right(primes, b)

    def prime_sum(b):
        return prefix[count(b)]

    assert list(search(4, 500, prime_sum, count)) == [(7, 9, 11)]
    for base, radius in [(4, 40), (1000, 300), (10000, 400), (50000, 750)]:
        candidates = set(candidate_ranks(base, prime_sum(base), radius))
        rank = 0
        for b in range(base + 1, base + 2 * radius + 1):
            if flags[b]:
                continue
            rank += 1
            if rank > radius:
                break
            discriminant = 8 * (triangle(b) - prime_sum(b)) + 1
            if isqrt(discriminant) ** 2 == discriminant:
                assert rank in candidates
    print("Search control hit (t, B, p) = (7, 9, 11)")


def test_existing_high_anchor():
    base = 36_000_000_000_000
    prime_sum = 21_103_280_378_519_028_562_369_405
    assert list(candidate_ranks(base, prime_sum, 10_000)) == []
    assert list(candidate_ranks(base, prime_sum, 20_000)) == [12_800]
    assert list(candidate_ranks(base, prime_sum, 20_000, first_rank=12_800)) == [12_800]
    assert list(candidate_ranks(base, prime_sum, 20_000, first_rank=12_801)) == []

    # Independent segmented sieve inside previously covered cutoffs.
    width = 20_000
    primes = sieve(isqrt(base + width))
    segment = bytearray([1]) * width
    for p in range(2, len(primes)):
        if primes[p]:
            start = (-base - 1) % p
            if start < width:
                segment[start:width:p] = bytes((width - 1 - start) // p + 1)
    rank = 0
    for b, is_prime in enumerate(segment, base + 1):
        if is_prime:
            prime_sum += b
            continue
        rank += 1
        discriminant = 8 * (triangle(b) - prime_sum) + 1
        deficit = discriminant - isqrt(discriminant) ** 2
        assert deficit > 0
        if rank == 12_800:
            assert b == 36_000_000_013_243
            assert deficit == 141_635_325_472_525
    assert rank == 19_346
    assert prime_sum == 21_103_280_402_063_028_568_828_969
    print("36T + 10,000: no candidate; 36T + 20,000: one rejected candidate")


if __name__ == "__main__":
    test_small()
    test_existing_high_anchor()
