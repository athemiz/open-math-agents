"""Reconstruct the genuine cutoffs in two small fixed controls."""

from dataclasses import dataclass
from itertools import accumulate
from math import isqrt


def triangle(index):
    return index * (index + 1) // 2


@dataclass(frozen=True)
class Cut:
    prime: int
    target: int
    upper: int
    lower: int
    excess_triangular: int
    excess_nonprime: int

    @property
    def excess_difference(self):
        return self.excess_nonprime - self.excess_triangular


def main():
    limit = 137
    primes = {
        n for n in range(2, limit + 1)
        if all(n % divisor for divisor in range(2, isqrt(n) + 1))
    }
    prime_sums = [0, *accumulate(n if n in primes else 0 for n in range(1, limit + 1))]
    nonprime_sums = [triangle(n) - prime_sums[n] for n in range(limit + 1)]

    def cut(prime):
        assert prime in primes
        target = prime_sums[prime]
        upper = next(n for n in range(1, limit + 1) if triangle(n) >= target)
        lower = next(n for n in range(1, limit + 1) if nonprime_sums[n] >= target)
        return Cut(prime, target, upper, lower, triangle(upper) - target,
                   nonprime_sums[lower] - target)

    first, last = cut(113), cut(137)
    assert (first.upper, first.lower, first.excess_triangular, first.excess_nonprime) == (56, 65, 3, 51)
    assert (last.upper, last.lower, last.excess_triangular, last.excess_nonprime) == (63, 72, 28, 1)
    omitted = sorted(set(range(first.lower + 1, last.lower + 1)) & primes)
    assert omitted == [67, 71]
    advance = last.upper - first.upper
    assert advance == last.lower - first.lower == 7
    correction = advance * (first.lower - first.upper)
    assert correction + max(last.upper, first.lower) == 128 <= 2 * (first.lower + 1) == 132
    assert last.excess_difference - first.excess_difference == correction - sum(omitted) == -75
    print("Raw advances:", first, last, "omitted", omitted)

    first, last = cut(11), cut(13)
    assert (first.target, first.upper, first.lower, first.excess_triangular, first.excess_nonprime) == (28, 7, 9, 0, 0)
    assert (last.target, last.upper, last.lower, last.excess_triangular, last.excess_nonprime) == (41, 9, 12, 4, 9)
    omitted = sorted(set(range(first.lower + 1, last.lower + 1)) & primes)
    lower_terms = sorted(set(range(first.lower + 1, last.lower + 1)) - primes)
    advance = last.upper - first.upper
    assert advance == len(lower_terms) == 2
    assert omitted == [11] and lower_terms == [10, 12]
    moment = sum(n > q for n in lower_terms for q in omitted)
    assert moment == 1
    assert last.excess_difference - first.excess_difference == advance * (first.lower - first.upper) + moment == 5
    print("Count advances:", first, last, "omitted", omitted, "moment", moment)


if __name__ == "__main__":
    main()
