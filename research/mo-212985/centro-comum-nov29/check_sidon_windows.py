"""Check the cross determinant and every subset of a short window, exactly."""

from collections import Counter
from fractions import Fraction
from itertools import combinations


def check_cancellation():
    coefficient = Fraction(7, 16)
    for x in (Fraction(8), Fraction(37, 3), Fraction(1001)):
        for ratio in (Fraction(7, 6), Fraction(3, 2)):
            for i in range(1, 6):
                for j in range(1, 6):
                    u, v = ratio**i, ratio**j
                    def point(multiplier):
                        arg = x * multiplier
                        return arg + coefficient / arg
                    cross = point(1) * point(u * v) - point(u) * point(v)
                    assert cross == coefficient * (u - 1/u) * (v - 1/v)


def check_windows(size):
    offsets = [(i, j) for i in range(1, size) for j in range(i, size - i)]
    for mask in range(1 << size):
        occupied = {k for k in range(size) if mask & (1 << k)}
        differences = Counter(b - a for a, b in combinations(sorted(occupied), 2))
        repeat = any(multiplicity > 1 for multiplicity in differences.values())
        pattern = any({k+i, k+j, k+i+j} <= occupied
                      for k in occupied for i, j in offsets)
        assert repeat == pattern
        if not pattern:
            assert len(occupied) * (len(occupied) - 1) // 2 <= size - 1


if __name__ == "__main__":
    check_cancellation()
    check_windows(12)
    print("150 exact cross determinants and all 4096 subsets of 12 indices verified")
