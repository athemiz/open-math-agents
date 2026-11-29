"""Exhaust the primitive factor models with both odd primes at least 2^23."""

from bisect import bisect_left, bisect_right
from itertools import combinations
import json
from math import gcd, isqrt


BASE_MIN = 1 << 23
J_MAX = 1 << 230
ODD_PART_MAX = 1 << 345


def prime_trial_divisors():
    primes = []
    for n in range(2, 252):
        if all(n % p for p in primes if p * p <= n):
            primes.append(n)
    return primes


def floor_root(value, degree):
    lo, hi = 0, 1 << ((value.bit_length() + degree - 1) // degree)
    while lo + 1 < hi:
        middle = (lo + hi) // 2
        if middle**degree <= value:
            lo = middle
        else:
            hi = middle
    return lo


def possible_bases():
    result = set()
    for n in range(1, 106):
        root = 1 << n
        result.update(range(root - 29, root + 30, 2))
        for d in range(2, 5):
            root = floor_root(1 << n, d)
            result.update((root, root + 1))
    primes = prime_trial_divisors()
    return [a for a in sorted(result) if a > BASE_MIN and all(a % p for p in primes)]


def odd_parts(a, b):
    powers_b = [(1, 0)]
    while powers_b[-1][0] * b < ODD_PART_MAX:
        powers_b.append((powers_b[-1][0] * b, 2))
    out = []
    a_power, a_mask = 1, 0
    while a_power < ODD_PART_MAX:
        for b_power, b_mask in powers_b:
            value = a_power * b_power
            if value >= ODD_PART_MAX:
                break
            if value != 1:
                out.append((value, a_mask | b_mask))
        a_power *= a
        a_mask = 1
    return sorted(out)


def largest_D(product_bound, shift):
    return (isqrt(shift * shift + 4 * product_bound) - shift) // 2


def D_window(h, J):
    shift = J - h
    # Replace log R by 0.7 times a safe integer upper bound for log_2 R.
    width = 21 * (J.bit_length() - (h == 2)) * h * J * J
    divisor = 160 * h
    floor = (10 * J**3 - width + divisor - 1) // divisor
    ceiling = (10 * J**3 + width) // divisor
    lower = max(2 * J + 1, largest_D(floor - 1, shift) + 1)
    limit_E = isqrt((J**3 - 1) // h)
    return lower, min(largest_D(ceiling, shift), limit_E - shift)


def replay():
    bases = possible_bases()
    statistics = dict(bases=len(bases), pairs=0, lower_parts=0, upper_parts=0)
    survivors = []
    for a, b in combinations(bases, 2):
        if gcd(a, b) != 1:
            continue
        statistics["pairs"] += 1
        odd = odd_parts(a, b)
        masks = dict(odd)
        values = [value for value, mask in odd]
        for J, J_mask in odd:
            if J >= J_MAX:
                break
            statistics["lower_parts"] += 1
            h = 2
            shift = J - h
            lower, upper = D_window(h, J)
            for D_coeff in (1, 2):
                begin = bisect_left(values, (lower + D_coeff - 1) // D_coeff)
                end = bisect_right(values, upper // D_coeff)
                for D_odd, D_mask in odd[begin:end]:
                    statistics["upper_parts"] += 1
                    D = D_coeff * D_odd
                    E = D + shift
                    E_coeff = 3 - D_coeff
                    if E % E_coeff or (E // E_coeff) % 2 != 1:
                        continue
                    E_mask = masks.get(E // E_coeff, 0)
                    if not E_mask or J_mask | D_mask | E_mask != 3:
                        continue
                    if J_mask & D_mask & E_mask:
                        continue
                    if h * E * E >= J**3:
                        continue
                    survivors.append((a, b, h, J, D, E))
    return {**statistics, "survivors": survivors}


if __name__ == "__main__":
    print(json.dumps(replay(), indent=2))
