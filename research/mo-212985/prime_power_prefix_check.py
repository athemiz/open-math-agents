"""Check the finite part of the triangular prime-prefix classification."""

from fractions import Fraction
from math import factorial, isqrt


def primes_below(limit):
    """Yield primes strictly below a positive bound in increasing order."""
    if limit <= 2:
        return
    # Entry i represents the odd number 2*i + 1.
    odd = bytearray([1]) * (limit // 2)
    odd[0] = 0
    for prime in range(3, isqrt(limit - 1) + 1, 2):
        if odd[prime // 2]:
            start = prime * prime // 2
            length = 1 + (len(odd) - 1 - start) // prime
            odd[start::prime] = bytes(length)
    yield 2
    for index, present in enumerate(odd):
        if present:
            yield 2 * index + 1


def run():
    small, large = 110_118_925, 220_000_000_000
    # From 1/7! onward the successive ratios in the series for e are at most 1/8.
    tail = Fraction(8, 7 * factorial(7))
    assert sum(Fraction(1, factorial(k)) for k in range(7)) + tail < Fraction(68, 25)
    for limit, log_floor, denominator in ((small, 18, 17), (large, 26, 25)):
        assert Fraction(68, 25) ** log_floor < limit
        u = Fraction(1, log_floor)
        bound = u + u**2 / 2 + u**3 / 2 + Fraction(53, 40) * u**4
        assert bound < Fraction(1, denominator)

    total = count = 0
    hits = []
    for prime in primes_below(small):
        count += 1
        total += prime
        discriminant = 8 * total + 1
        root = isqrt(discriminant)
        if root * root == discriminant:
            complement = prime * (prime + 1) // 2 - total
            hits.append((prime, (root - 1) // 2, total, complement))

    assert count == 6_309_821 and total == 336_819_549_016_546
    assert [prime for prime, _, _, _ in hits] == [5, 11, 1327, 8539, 1207429]
    assert hits[0] == (5, 4, 10, 5)
    assert all(value > 2 and value % 4 == 2 for _, _, _, value in hits[1:])

    assert (5 * 3**16 - 1) // 2 < small
    assert (5 * 3**23 - 1) // 2 >= large
    for exponent, factor in zip(range(17, 23), (11, 2, 7, 2, 101573, 2), strict=True):
        candidate = (5 * 3**exponent - 1) // 2
        assert small <= candidate < large
        assert 1 < factor < candidate and candidate % factor == 0

    print("Primes below", small, "and their sum:", count, total)
    print("p, t, P(p), C(p)")
    for row in hits:
        print(*row)


if __name__ == "__main__":
    run()
