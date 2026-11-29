"""Check reduced j-denominator separation in the archived lower-prefix data."""

from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path


def cut_invariant(t, b, p):
    a, d, f = [4 * n * (n + 1) for n in (t, b, p)]
    left = a * (f - d)
    right = d * (f - a)
    discriminant = 16 * (left * right * (right - left)) ** 2
    c4 = 16 * (left**2 - left * right + right**2)
    return Fraction(c4**3, discriminant)


def main():
    data = json.loads(Path(__file__).with_name("cobertura_36t.json").read_bytes())
    denominators = {}
    cutoffs = []
    for row in data["all_triangular_nonprime_pairs"]:
        t, b, p = row["Index"], row["Endpoint"], row["UpperPrime"]
        value = int(row["Sum"])
        assert value == t * (t + 1) // 2
        assert int(row["Below"]) + int(row["Above"]) == p
        if t == b:
            assert (t, b, value) == (1, 1, 1)
            continue
        assert 0 < t < b < p
        invariant = cut_invariant(t, b, p)
        assert invariant.denominator % p == 0 and p not in denominators
        if value == 28:
            assert invariant == Fraction(15926164477356736, 6819697217025)
        denominators[p] = invariant.denominator
        cutoffs.append((b, p))
    pairs = list(combinations(denominators, 2))
    for p, q in pairs:
        assert denominators[p] % q or denominators[q] % p
    small = [(b, p) for b, p in cutoffs if b <= 400_000_000]
    largest_small_factor = max(b + p + 1 for b, p in small)
    print(f"{len(denominators)} nonsingular curves; {len(pairs)} separated pairs.")
    print(f"{len(small)} small curves; largest possible discriminant prime at most "
          f"{largest_small_factor:,}.")


if __name__ == "__main__":
    main()
