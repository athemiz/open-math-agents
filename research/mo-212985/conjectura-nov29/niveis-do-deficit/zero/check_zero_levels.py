"""Check the small-height exceptions and the two-endpoint divisibility identities."""

from bisect import bisect_left
from itertools import accumulate
import json
from math import gcd, isqrt
from pathlib import Path


HERE = Path(__file__).resolve().parent


def triangular(t):
    return t * (t + 1) // 2


def lower_levels():
    primes = []
    for n in range(2, 10_001):
        if all(n % p for p in primes if p * p <= n):
            primes.append(n)
    prime_set = set(primes)
    prime_sums = list(accumulate(primes, initial=0))
    j = 0
    C = 0
    B_prime_sum = 0
    last_level = 0
    for B in range(1, 1000):
        if B in prime_set:
            B_prime_sum += B
            continue
        j += 1
        C += B
        end_level = (isqrt(8 * C + 1) - 1) // 2 - j
        assert last_level <= end_level
        for k in range(last_level + 1, end_level + 1):
            assert C == triangular(B) - B_prime_sum
            delta = 1 + 8 * (B * (B - j - k) - B_prime_sum)
            A0 = 2 * C + B * (2 * B - 1 - 2 * k - 2 * j)
            square = B * B * delta
            mass_ceiling = (A0 - isqrt(square) + 1) // 2
            assert C - B < mass_ceiling <= C
            rank = bisect_left(prime_sums, mass_ceiling)
            p, q = primes[rank - 1 : rank + 1]
            Y = prime_sums[rank]
            assert prime_sums[rank - 1] == Y - p < mass_ceiling <= Y
            assert prime_sums[rank + 1] == Y + q
            assert gcd(B, p) == 1 and p * p < square < B**4 and p < B * B

            A = A0 - 2 * Y
            N, r = divmod(A * A - square, 4)
            assert r == 0 and -p * B * B < N <= 0
            mass_difference = Y - C
            M = B * (k + j) + mass_difference
            assert N == M * M + B * M - 2 * B * B * Y
            lower_congruence = mass_difference % B == 0
            assert lower_congruence == (N % (B * B) == 0)
            if lower_congruence:
                index = k + j + mass_difference // B
                assert N == 2 * B * B * (triangular(index) - Y)
            norm_prev = ((A + 2 * p)**2 - square) // 4
            norm_next = ((A - 2 * q)**2 - square) // 4
            assert norm_prev % p == N % p and norm_next % q == N % q
            assert q * norm_prev + p * norm_next == (p + q) * (p * q + N)
            yield {"k": k, "B": B, "p": p, "next_prime": q, "C_B": C, "P_p": Y,
                   "delta": delta, "mass_ceiling": mass_ceiling, "norm": N,
                   "rational": isqrt(delta)**2 == delta,
                   "mass_difference_mod_B": mass_difference % B, "norm_mod_p": N % p,
                   "preceding_norm": norm_prev, "successor_norm": norm_next,
                   "successor_norm_mod_next_prime": norm_next % q}
        last_level = end_level


def replay():
    rows = list(lower_levels())
    lower_survivors = [row for row in rows if row["mass_difference_mod_B"] == 0]
    prime_survivors = [row for row in rows if row["norm_mod_p"] == 0]
    combined = [row["k"] for row in lower_survivors if row["norm_mod_p"] == 0]
    assert combined == [2]
    source = HERE.parent / "catalogo" / "catalog.json"
    catalog = json.loads(source.read_text(encoding="utf-8"))["rows"]
    catalog_survivors = [row["B"] for row in catalog if int(row["E"]) % row["B"] == 0]
    composites = [n for n in range(1, 1021) if n == 1 or
                  any(n % d == 0 for d in range(2, isqrt(n) + 1))]
    composite_sums = list(accumulate(composites, initial=0))
    local_transport_checks = 0
    for index, B in enumerate(composites, start=1):
        if not 100 <= B < 1000:
            continue
        for m in range(1, 6):
            target = composite_sums[index] + m * B
            first = bisect_left(composite_sums, target)
            assert first == index + m
            offsets = sum(n - B for n in composites[index:first])
            assert 0 < composite_sums[first] - target == offsets <= m * (m + 1)
            local_transport_checks += 1
    return {"small_bound_exclusive": 1000, "levels": len(rows),
            "rational": sum(row["rational"] for row in rows),
            "lower_congruence": lower_survivors, "prime_norm_divisibility": prime_survivors,
            "both": combined, "audited_lower_catalog": len(catalog),
            "lower_congruence_in_catalog_B": catalog_survivors,
            "local_transport_checks": local_transport_checks}


if __name__ == "__main__":
    print(json.dumps(replay(), indent=2))
