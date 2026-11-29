#!/usr/bin/env python3
"""Check signed floor sums and certificate completeness on small models."""

from fractions import Fraction
from itertools import combinations
from math import floor, isqrt

from check_chords import Block, check_case, floor_sum, point_count, prime_triangles, sparse_points, triangle


def signed_sums():
    tests = 0
    for n in range(9):
        for modulus in range(1, 11):
            for a in range(-11, 12):
                for b in range(-11, 12):
                    expected = sum((a * i + b) // modulus for i in range(n))
                    assert floor_sum(n, modulus, a, b) == expected
                    tests += 1
    return tests


def strip_controls():
    checks = 0
    for numerator in range(-9, 10):
        slope = Fraction(numerator, 7)
        for offset in range(-8, 9):
            low, high = Fraction(offset, 11), Fraction(offset + 8, 11)
            actual = []
            for k in range(-8, 11):
                first = -floor(-slope * k - low)
                last = floor(slope * k + high)
                actual.extend((k, t) for t in range(first, last + 1))
            count = point_count(-8, 10, slope, low, high)
            assert list(sparse_points(-8, 10, slope, low, high, count)) == actual
            checks += 1
    return checks


def triangular_check(mass):
    square = isqrt(8 * mass + 1)
    return (square - 1) // 2 if square**2 == 8 * mass + 1 else None


def small_models():
    checks = 0
    progression = tuple(range(3, 19, 2))
    for size in range(1, len(progression) + 1):
        for terms in combinations(progression, size):
            for init in (0, 2, 7, 60):
                block = Block.make(progression[0], progression[-1], 2, size, init, init + sum(terms))
                _, accepted = prime_triangles(block)
                mass = init
                for rank, term in enumerate(terms, 1):
                    mass += term
                    assert block.distance_bound(mass) == 0
                    t = triangular_check(mass)
                    if t is not None:
                        assert (rank, t) in accepted
                checks += 1
    return checks


def genuine_controls():
    # At the prime endpoints 5 and 11 the upper values are 10 and 28.
    # The lower prefix attains 28 at 9 but skips 10 between 4 and 6.
    upper = [[2, 1, 2], [11, 5, 28]]
    lower = [[2, 1, 2], [7, 4, 17], [9, 4, 17]]
    keep = check_case(upper, lower)["survivors"]
    assert [2, 4] not in keep
    assert [4, 7] in keep
    assert check_case([[11, 5, 28], [12, 5, 28]], None)["upper_ranks"] == 0
    assert triangle(7) == 28


if __name__ == "__main__":
    print(f"signed floor sums: {signed_sums()}")
    print(f"signed strip ranges: {strip_controls()}")
    print(f"ordered-subset controls: {small_models()}")
    genuine_controls()
    print("genuine controls: 10 rejected, 28 retained, empty block rejected")
