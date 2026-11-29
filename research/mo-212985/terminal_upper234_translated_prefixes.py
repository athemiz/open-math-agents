"""Check the exact translated-prefix strip on genuine small prime data."""

import argparse
from bisect import bisect_left, bisect_right
from itertools import accumulate
from math import isqrt


def triangular(index):
    return index * (index + 1) // 2


def sieve(limit):
    is_prime = bytearray(b"\x01") * (limit + 1)
    is_prime[:2] = b"\0\0"
    for q in range(2, isqrt(limit) + 1):
        if is_prime[q]:
            is_prime[q * q : limit + 1 : q] = b"\0" * ((limit - q * q) // q + 1)
    primes = [n for n in range(2, limit + 1) if is_prime[n]]
    prefix = list(accumulate(primes, initial=0))
    return is_prime, [0, *primes], prefix


def check(lower_limit):
    limit = (lower_limit + 35) * max(32, lower_limit.bit_length())
    is_prime, primes, prefix = sieve(limit)

    def nonprime_sum(n):
        return triangular(n) - prefix[bisect_right(primes, n) - 1]

    def nonprime_count(n):
        return n - bisect_right(primes, n) + 1

    assert prefix[1:4] == [2, 5, 10]
    assert triangular(1) < 2 < triangular(2) < 5 < triangular(3)
    assert prefix[3] == triangular(4) and prefix[3] % 5 == 0
    assert nonprime_sum(4) == 5 < 10 < 11 == nonprime_sum(6) and is_prime[5]

    checked = {"at_first_reaching_prefix": 0, "independently_centered": 0}
    anchors = []
    for b0 in range(2, lower_limit + 1):
        if is_prime[b0]:
            continue
        target = nonprime_sum(b0)
        root = isqrt(8 * target + 1)
        if root * root != 8 * target + 1:
            continue
        t = (root - 1) // 2
        h = b0 - t
        if not h:
            continue
        k = bisect_left(prefix, target)
        p = primes[k]
        excess = prefix[k] - target
        anchors.append((b0, t, p, h, excess))
        def defect(i):
            return prefix[i] - prefix[k] - p * (i - k)

        neighbors = []
        for stride, start in ((-1, k), (1, k + 1)):
            i = start
            while 1 <= i < len(primes) and defect(i) < h:
                neighbors.append(i)
                i += stride
            assert i < len(primes), "increase the sieve limit"

        for b in range(max(1, b0 - h + 1), b0 + h):
            if is_prime[b]:
                continue
            d = abs(b - b0)
            j = nonprime_count(b) - nonprime_count(b0)
            if t + j < 0:
                continue
            error = nonprime_sum(b) - triangular(t + j)
            if b > b0:
                assert h <= error <= d * (h + d)
            elif b < b0:
                assert -d * h <= error < 0
            else:
                assert error == 0

            for i in neighbors:
                delta = defect(i)
                if d * (h + d) + delta >= p:
                    continue
                centered = error - prefix[i] + prefix[k]
                assert (centered % p == 0) == (b == b0 and i in (k, k - 1))
                checked["independently_centered"] += 1
                if delta + excess >= h or d * (h + d) + delta + excess >= p:
                    continue
                numerator = error - prefix[i] + target
                assert (numerator % p == 0) == (
                    b == b0 and i in (k, k - 1) and excess == 0
                )
                checked["at_first_reaching_prefix"] += 1

    # These actual prefixes realize the excluded endpoint D+excess=h.
    for b0, t, p, b, q in ((9, 7, 11, 10, 13), (34, 29, 59, 35, 59)):
        k = primes.index(p)
        i = primes.index(q)
        target = nonprime_sum(b0)
        j = nonprime_count(b) - nonprime_count(b0)
        error = nonprime_sum(b) - triangular(t + j)
        h = b0 - t
        delta = prefix[i] - prefix[k] - p * (i - k)
        excess = prefix[k] - target
        assert error == delta + excess == h
        assert (error - prefix[i] + target) % p == 0
        print(f"boundary B={b0}, t={t}, p={p}, b={b}, q={q}, E=D+excess={h}")

    print(f"lower_limit={lower_limit}, anchors={anchors}, checked_pairs={checked}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable the arithmetic checks.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lower-limit", type=int, default=300000)
    check(parser.parse_args().lower_limit)
