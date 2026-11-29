"""Enumerate both residuals around each prime sum in two different orders."""

from array import array
from bisect import bisect_left, bisect_right
from math import isqrt


def triangular(n):
    return n * (n + 1) // 2


def prime_mask(limit):
    mask = bytearray([1]) * (limit + 1)
    mask[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if mask[p]:
            start = p * p
            mask[start::p] = bytes(1 + (limit - start) // p)
    return mask


def tables(limit):
    mask = prime_mask(limit)
    primes, upper, lower = array("I"), array("Q"), array("Q", [0])
    p_sum = 0
    for n in range(1, limit + 1):
        if mask[n]:
            p_sum += n
            primes.append(n)
            upper.append(p_sum)
        else:
            lower.append(lower[-1] + n)
    return primes, upper, lower


def radius(x):
    lo, hi = 0, x
    while hi - lo > 1:
        m = (lo + hi) // 2
        if m ** 5 <= x ** 3:
            lo = m
        else:
            hi = m
    return lo


def test_band(x, primes, upper, lower):
    d = radius(x)
    start, stop = bisect_left(primes, x), bisect_left(primes, 2 * x)
    direct = []
    for i in range(start, stop):
        y = upper[i]
        t = (isqrt(8 * y + 1) - 1) // 2
        if min(y - triangular(t), triangular(t + 1) - y) > d:
            continue
        j = bisect_left(lower, y)
        if min(y - lower[j - 1], lower[j] - y) <= d:
            direct.append(i)

    # Walk the nonprime intervals in order. For each triangular center, find
    # prime sums in the intersection of its interval and each lower interval.
    y_min, y_max = upper[start] - d, upper[stop - 1] + d
    t = (isqrt(8 * y_min + 1) - 1) // 2
    first_j = bisect_left(lower, y_min - 2 * d)
    reverse = set()
    while (center := triangular(t)) <= y_max:
        while lower[first_j] < center - 2 * d:
            first_j += 1
        j = first_j
        while lower[j] <= center + 2 * d:
            lo = max(center, lower[j]) - d
            hi = min(center, lower[j]) + d
            reverse.update(range(bisect_left(upper, lo, start, stop),
                                 bisect_right(upper, hi, start, stop)))
            j += 1
        t += 1
    if direct != sorted(reverse):
        raise AssertionError(f"The two enumerations differ on [{x},{2*x}).")
    return d, stop - start, len(direct)


if __name__ == "__main__":
    tables_by_rank = tables(2 ** 21)
    print("X radius primes near")
    for power in range(10, 21):
        x = 2 ** power
        print(x, *test_band(x, *tables_by_rank))
