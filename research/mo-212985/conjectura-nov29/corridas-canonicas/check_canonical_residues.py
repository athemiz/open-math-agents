import json
from bisect import bisect_left
from itertools import accumulate
from math import gcd, isqrt, lcm


def triangle(index):
    return index * (index + 1) // 2


def sieve(limit):
    is_prime = bytearray(b"\x01") * (limit + 1)
    is_prime[:2] = b"\x00\x00"
    for prime in range(2, isqrt(limit) + 1):
        if is_prime[prime]:
            start = prime * prime
            is_prime[start::prime] = b"\x00" * ((limit - start) // prime + 1)
    return is_prime


def verify_two_upper_jumps():
    tested = 0
    for lower_modulus in range(1, 25):
        for upper_power in range(6):
            for three in (1, 3):
                if three == 1 and upper_power > 1 and lower_modulus % 8 == 0:
                    continue
                if three == 3 and lower_modulus % 3 == 0:
                    continue
                if three == 3 and upper_power and lower_modulus % 4 == 0:
                    continue
                upper_modulus = three * 2**upper_power
                period = lcm(lower_modulus, 2 * upper_modulus)
                all_residues = set(range(upper_modulus))
                for target_index in range(lower_modulus):
                    triangular = {
                        triangle(t) % upper_modulus
                        for t in range(target_index, period, lower_modulus)
                    }
                    for increment in range(upper_modulus):
                        if gcd(increment, upper_modulus) == 1:
                            assert triangular | {
                                (value - increment) % upper_modulus for value in triangular
                            } == all_residues
                            tested += 1
    return tested


def verify_band(start):
    limit = 16 * start
    is_prime = sieve(limit)
    primes = [n for n in range(2, limit + 1) if is_prime[n]]
    prime_sums = list(accumulate(primes, initial=0))
    assert prime_sums[-1] > triangle(2 * start)
    race_3 = list(accumulate((0 if p == 3 else 1 if p % 3 == 1 else -1
                              for p in primes), initial=0))

    upper_moduli_and_lower_moduli = [(2, 30), (3, 5), (3, 8), (12, 10), (16, 12), (32, 7)]
    counts = {pair: set() for pair in upper_moduli_and_lower_moduli}
    first_simultaneous_zero = None
    upper_rank = 1
    lower_prime_rank = 0
    cutoff = 1
    lower_sum = 1
    lower_data = []
    for t in range(start, 2 * start + 1):
        target = triangle(t)
        while prime_sums[upper_rank] < target:
            upper_rank += 1
        while lower_sum < target:
            cutoff += 1
            if is_prime[cutoff]:
                lower_prime_rank += 1
            else:
                lower_sum += cutoff
        p = primes[upper_rank - 1]
        lower_prime_sum = prime_sums[lower_prime_rank]
        assert not is_prime[cutoff]
        assert triangle(cutoff) - lower_prime_sum == lower_sum
        assert prime_sums[upper_rank - 1] < target <= prime_sums[upper_rank]
        assert lower_sum - cutoff < target <= lower_sum
        assert race_3[upper_rank] % 3 == prime_sums[upper_rank] % 3
        assert race_3[lower_prime_rank] % 3 == lower_prime_sum % 3
        h = cutoff - t
        assert triangle(h) + h * t - lower_prime_sum == lower_sum - target
        lower_data.append((h, lower_prime_rank))

        upper_error = prime_sums[upper_rank] - target
        lower_error = lower_sum - target
        if p < 4 * upper_error < 3 * p and 0 < lower_error < cutoff:
            for pair, grid in counts.items():
                upper, lower = pair
                if gcd(h, lower) == 1:
                    grid.add((upper_error % upper, lower_error % lower))
            if first_simultaneous_zero is None and upper_error % 3 == lower_error % 5 == 0:
                first_simultaneous_zero = {
                    "t": t, "B": cutoff, "p": p, "P_B": lower_prime_sum,
                    "P_p": prime_sums[upper_rank], "T_t": target,
                    "E_P": upper_error, "E_C": lower_error,
                    "race_at_p_mod_3": race_3[upper_rank] % 3,
                }
    assert first_simultaneous_zero is not None

    # Choose last upward steps using just the integer samples, then inspect
    # each intervening interval with constant lower prime sum independently.
    left = start // 4
    right = 3 * start // 4
    last_up_steps = {}
    for i in range(left + 1, right + 1):
        previous_h, previous_rank = lower_data[i - 1]
        h, rank = lower_data[i]
        assert h <= previous_h + 1
        if h == previous_h + 1:
            assert rank > previous_rank
            last_up_steps[h] = i
    low_h, _ = lower_data[left]
    high_h, _ = lower_data[right]
    lengths = []
    for h in range(low_h + 1, high_h):
        first = last_up_steps[h]
        rank = lower_data[first][1]
        following = first + 1
        while following <= right and lower_data[following][1] == rank:
            following += 1
        assert all(lower_data[i] == (h, rank) for i in range(first, following))
        if following <= right:
            q, q_after = primes[rank - 1:rank + 1]
            assert q_after - q - 2 <= following - first
        lengths.append(following - first)

    assert bisect_left(prime_sums, triangle(2 * start)) == upper_rank
    return {
        "X": start,
        "tested_indices": start + 1,
        "last_up_steps": len(lengths),
        "longest_frozen_interval": max(lengths),
        "residue_grids": {f"{upper},{lower}": len(counts[upper, lower])
                          for upper, lower in upper_moduli_and_lower_moduli},
        "first_simultaneous_zero_mod_3_and_5": first_simultaneous_zero,
    }


if __name__ == "__main__":
    bands = [verify_band(2**power) for power in (12, 14, 16, 18)]
    print(json.dumps({
        "two_upper_jump_tests": verify_two_upper_jumps(),
        "bands": bands,
    }, indent=2))
