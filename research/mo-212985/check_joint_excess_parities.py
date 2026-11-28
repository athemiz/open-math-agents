"""Audit both canonical endpoints and their residues with exact integers."""

from bisect import bisect_left
from math import isqrt


def triangular(n):
    return n * (n + 1) // 2


def sieve(limit):
    prime = bytearray(b"\1") * (limit + 1)
    prime[:2] = b"\0\0"
    for q in range(2, isqrt(limit) + 1):
        if prime[q]:
            prime[q * q :: q] = bytes((limit - q * q) // q + 1)
    return prime


def main():
    limit = 2**23
    prime = sieve(limit)
    p_sum = c_sum = u_sum = j = b = 0
    small_nonprime_prefix = []
    small_endpoints = []
    prefix = 0
    for n in range(1, 100_001):
        if not prime[n]:
            prefix += n
            small_nonprime_prefix.append(prefix)
            small_endpoints.append(n)
    tables = {}
    exact = []
    for p in range(2, limit):
        if not prime[p]:
            continue
        p_sum += p
        j += 1
        if p_sum % 2 != (j - 1) % 2:
            raise AssertionError("prime-prefix parity")
        t = (isqrt(8 * p_sum + 1) - 1) // 2
        a = t if triangular(t) == p_sum else t + 1
        while c_sum < p_sum:
            b += 1
            if prime[b]:
                u_sum += b
            else:
                c_sum += b
        if p_sum <= small_nonprime_prefix[-1]:
            assert b == small_endpoints[bisect_left(small_nonprime_prefix, p_sum)]
        e1, e2 = triangular(a) - p_sum, c_sum - p_sum
        h = b - a
        assert 0 <= e1 < a and 0 <= e2 < b
        assert e2 - e1 == h * a + triangular(h) - u_sum
        if not e1 and not e2:
            exact.append((p_sum, p, a, b))
        scale = p.bit_length() - 1
        if scale < 18:
            continue
        counts, close = tables.setdefault(scale, ([0] * 4, [0] * 4))
        bucket = 2 * (e1 % 2) + e2 % 2
        counts[bucket] += 1
        if 0 < 10 * e1 < a and 0 < 10 * e2 < b:
            close[bucket] += 1
    assert exact == [(28, 11, 7, 9)]
    print("2^k <= p < 2^(k+1); bins (even,even), (even,odd), (odd,even), (odd,odd)")
    for k, (counts, close) in tables.items():
        assert min(close) > 0
        print(k, counts, close)
    print("exact", exact)


if __name__ == "__main__":
    main()
