"""Verify the four fixed genuine pivot controls without searching for new hits."""

from bisect import bisect_left, bisect_right
from itertools import accumulate
from math import isqrt


def triangle(index):
    return index * (index + 1) // 2


def main():
    limit = 100_000
    prime_flag = bytearray([1]) * (limit + 1)
    prime_flag[0] = prime_flag[1] = 0
    for divisor in range(2, isqrt(limit) + 1):
        if prime_flag[divisor]:
            start = divisor * divisor
            prime_flag[start : limit + 1 : divisor] = bytes((limit - start) // divisor + 1)

    primes = [n for n in range(1, limit + 1) if prime_flag[n]]
    nonprimes = [n for n in range(1, limit + 1) if not prime_flag[n]]
    prime_sums = [0, *accumulate(primes)]
    nonprime_sums = [0, *accumulate(nonprimes)]

    def counts(t):
        target = triangle(t)
        return bisect_left(nonprime_sums, target), bisect_left(prime_sums, target)

    cases = [
        (7, 9, 11, 0, 0, 11, 1),
        (37, 44, 73, 6, 9, 431, 3),
        (1936, 2085, 5527, 114, 222, 1_575_713, 6),
        (29442, 31053, 97549, 1380, 21210, 384_723_465, 30),
    ]
    for t, expected_b, expected_p, expected_ec, expected_ep, expected_s, modulus in cases:
        target = triangle(t)
        j, k = counts(t)
        assert counts(t - 1) == (j, k)
        assert counts(t + 1) == (j + 1, k + 1)
        b, p = nonprimes[j - 1], primes[k - 1]
        ec = nonprime_sums[j] - target
        ep = prime_sums[k] - target
        assert (b, p, ec, ep) == (expected_b, expected_p, expected_ec, expected_ep)
        assert 0 <= ec < b - t and 0 <= ep <= t

        prime_at_t = prime_sums[bisect_right(primes, t)]
        prime_at_b = prime_sums[bisect_right(primes, b)]
        d = prime_at_b - prime_at_t
        n = nonprime_sums[j] - (target - prime_at_t)
        s = prime_sums[k] - prime_at_b
        assert s == expected_s
        assert n - prime_at_t == ec
        assert d + s - (target - prime_at_t) == ep
        assert s + triangle(b) - 2 * target == ec + ep < b
        assert not (ec % modulus or ep % modulus)
        assert ((s + triangle(b) - 2 * target) % b == 0) == (t == 7)
        print(t, b, p, target, ec, ep, s, modulus)


if __name__ == "__main__":
    main()
