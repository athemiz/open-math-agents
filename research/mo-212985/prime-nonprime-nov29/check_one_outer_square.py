from fractions import Fraction
from itertools import combinations
from math import factorial, gcd, isqrt
from pathlib import Path
import json


STUDY = Path(__file__).resolve().parent.parent


def prime_sum(limit):
    return sum(
        q
        for q in range(2, limit + 1)
        if all(q % d for d in range(2, isqrt(q) + 1))
    )


def is_square(value):
    return value >= 0 and isqrt(value) ** 2 == value


def check_constants():
    e_upper = sum(Fraction(1, factorial(k)) for k in range(7))
    e_upper += Fraction(8, 7 * factorial(7))
    assert e_upper < Fraction(2719, 1000)
    cutoff = 36_200_000_000_000
    assert 2719**156 < 1000**156 * cutoff**5

    w = Fraction(156, 5)
    axler_bound = 1 / w + 1 / (2 * w**2) + 1 / (2 * w**3) + Fraction(53, 40) / w**4
    assert axler_bound < Fraction(59, 1800)
    assert 1 - 2 * Fraction(59, 1800) == Fraction(29, 30) ** 2
    assert (1 + Fraction(29, 30)) / (1 - Fraction(29, 30)) == 59
    assert 60 * 59 // 2 == 1770
    assert (59 + 1) // 2 == 30


def check_small_cutoffs():
    # The positive coefficients in the expansions propagate both inequalities.
    assert (23 * 25 - 42 * 5 - 113, 2 * 23 * 5 - 42) == (252, 188)
    assert (71 * 9 - 102 * 3 - 113, 2 * 71 * 3 - 102) == (220, 324)
    for small, large, upper_normalized_sum in ((5, 7, 3), (13, 17, 15)):
        for scale in (1, 3) if small == 5 else (1,):
            for center in (small, large):
                cutoff = (scale * center - 1) // 2
                prefix = prime_sum(cutoff)
                if cutoff in (2, 3, 7):
                    assert prefix - prime_sum(cutoff - 1) == cutoff
                else:
                    assert prefix != scale**2 * upper_normalized_sum


def check_primitive_examples():
    few_factors = []
    for m in range(2, 50):
        for n in range(1, m):
            if gcd(m, n) != 1 or (m - n) % 2 != 1:
                continue
            factors = [m, n, m - n, m + n]
            for first, second in combinations(factors, 2):
                assert gcd(first, second) == 1
                assert first * second >= m - 1
            for first, second, third in combinations(factors, 3):
                assert first * second * third >= m * (m - 1)
            larger, smaller = sorted((m * m - n * n, 2 * m * n), reverse=True)
            assert larger < m * smaller
            normalized = [factor // 2 if factor % 2 == 0 else factor for factor in factors]
            if sum(factor > 1 for factor in normalized) <= 2:
                few_factors.append((m, n, larger - smaller, m * m + n * n, larger + smaller))
    assert few_factors == [(2, 1, 1, 5, 7), (3, 2, 7, 13, 17)]


def check_archive():
    archive = STUDY / "auditoria_normas_a154587.json"
    if not archive.is_file():
        archive = STUDY.parent / "outputs" / archive.name
    data = json.loads(archive.read_text(encoding="utf-8"))
    assert len(data["rows"]) == 13
    square_outer_terms = []
    for row in data["rows"]:
        value, cutoff, prime, lower_sum = (row[field] for field in ("Y", "B", "p", "U"))
        assert cutoff * (cutoff + 1) // 2 == value + lower_sum
        left = 8 * (value - lower_sum) + 1
        right = 8 * (value + 2 * lower_sum) + 1
        assert left == row["N"]
        if is_square(left) or is_square(right):
            assert prime_sum(prime) == value
            assert prime_sum(cutoff) == lower_sum
            square_outer_terms.append((value, cutoff, prime, lower_sum, left, right))
    assert square_outer_terms == [(5, 4, 3, 5, 1, 121)]
    assert not is_square(8 * 5 + 1)
    assert prime_sum(11) == 28 and 9 * 10 // 2 - prime_sum(9) == 28
    print(f"Archived overlaps with a square outer term: {square_outer_terms}")


if __name__ == "__main__":
    check_constants()
    check_small_cutoffs()
    check_primitive_examples()
    check_archive()
    print("Verified the exact thresholds and the exceptional primitive shapes.")
