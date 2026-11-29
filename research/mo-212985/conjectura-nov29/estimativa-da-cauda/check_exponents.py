"""Check only the rational arithmetic of the RH-conditional estimate."""

from fractions import Fraction


count = Fraction(51, 86)
width = Fraction(35, 86)
gap = Fraction(51, 172)
rate_threshold = Fraction(8, 86)
aux_threshold = Fraction(7, 86)
block_threshold = Fraction(4, 86)
zero_height = Fraction(1, 4)
tail_saving = Fraction(6, 86)
approximation = Fraction(1, 2) + tail_saving
normal_cap = 3 * width - 1
normal_error = Fraction(11, 10)

short = Fraction("0.092")
medium = Fraction(1, 4)
intermediate_mesh = Fraction("0.32")

terms = {
    "large gaps and at most two starts per block": 1 - width,
    "smallest gaps": Fraction(1, 2) + short,
    "middle-gap mesh": intermediate_mesh + medium,
    "middle-gap irregular cells": 1 - intermediate_mesh - short,
    "last short-gap mesh": 2 * gap,
    "last short-gap irregular cells": 1 - gap - medium,
    "incomplete final block": width - gap,
    "full-block discrepancy tests": 1 - width - gap + 2 * block_threshold,
    "auxiliary-mesh deletions": 1 - 2 * gap + 2 * aux_threshold,
    "tail-block deletions": 1 - gap - zero_height + 2 * tail_saving,
    "rate-mesh deletions": 1 - 2 * gap + 2 * rate_threshold,
    "near-tangent main term": 1 - width - approximation - rate_threshold + 3 * normal_cap,
    "near-tangent normal error": 1 - width - approximation / 2 + normal_error * normal_cap,
    "near-tangent main rounding": 3 * normal_cap - 2 * rate_threshold,
    "near-tangent error rounding": normal_error * normal_cap,
    "transverse main term": 3 * normal_cap - aux_threshold,
    "transverse normal error": normal_error * normal_cap + rate_threshold,
}

for name, exponent in terms.items():
    assert exponent <= count, (name, exponent)
    print(f"{name}: {exponent}")

assert max(terms.values()) == count
assert 5 * width - 2 - block_threshold < 0
assert 2 * normal_cap < Fraction(1, 2)
assert tail_saving < min(zero_height / 2, Fraction(1, 6))
assert zero_height < 1 - width
assert approximation < 1 - width
assert 2 * rate_threshold < approximation
assert rate_threshold > aux_threshold > block_threshold
assert 1 - width > block_threshold
assert gap > max(aux_threshold, Fraction(1, 4))
assert Fraction(1, 2) - zero_height > aux_threshold

print(f"Maximum counting exponent: {count}")
