"""Verify the rank-weighted norm witnesses on the exact lower catalog."""

import argparse
from functools import lru_cache
import json
from math import gcd, isqrt
from pathlib import Path
import subprocess


HERE = Path(__file__).resolve().parent
WORK = HERE.parents[1]
CATALOG = WORK / "cobertura_36t.json"
WITNESSES = HERE.parent / "duas-fatoracoes-reais" / "transported_witnesses.json"


def read(path):
    return json.loads(path.read_text(encoding="utf-8"))


def sieve(limit):
    flags = bytearray(b"\1") * (limit + 1)
    flags[:2] = b"\0\0"
    for q in range(2, isqrt(limit) + 1):
        if flags[q]:
            flags[q*q:limit+1:q] = b"\0" * ((limit - q*q) // q + 1)
    return [q for q, is_prime in enumerate(flags) if is_prime]


def segment(lo, hi, prime_base):
    flags = bytearray(b"\1") * (hi - lo + 1)
    for q in prime_base:
        if q*q > hi:
            break
        first = max(q*q, -(-lo // q) * q)
        if first <= hi:
            flags[first-lo:hi-lo+1:q] = b"\0" * ((hi - first) // q + 1)
    return [lo + j for j, flag in enumerate(flags) if flag and lo + j > 1]


def triangle(n):
    return n * (n + 1) // 2


@lru_cache(maxsize=None)
def exact(executable, x, option):
    output = subprocess.check_output([str(executable), str(x), option, "--threads=2"], text=True, timeout=90)
    return int(output.strip())


def valuation(n, q):
    assert n
    value = 0
    while n % q == 0:
        value += 1
        n //= q
    return value


def endpoint_at_lag(p, lag, prime_base):
    if lag == 0:
        return p, 0
    radius = 64 * (abs(lag) + 1)
    while radius <= 65_536:
        primes = segment(max(1, p - radius), p + radius, prime_base)
        i = primes.index(p)
        j = i + lag
        if 0 <= j < len(primes):
            signed_sum = sum(primes[i+1:j+1]) if lag > 0 else -sum(primes[j+1:i+1])
            return primes[j], signed_sum
        radius *= 2
    raise AssertionError("No sufficiently wide local segment")


def norm_value(B, p, k, i, U, W, weight):
    full_area = i * p - W
    block_area = (i - k) * p - (W - U)
    deficiency = weight * triangle(B) - full_area
    N = (i - k) * (8 * deficiency + weight + 1) + i * (8 * block_area - 1)
    return N, full_area, block_area


def options(x, z, k, i, E, center_norm, prime_base, maximum_weight, cap):
    G = gcd(x, z)
    for weight in range(1, maximum_weight + 1):
        delta = (weight + 1) * z*z - x*x
        H = ((2*weight + 1)*x*x + 8*(weight + 1)*E) * ((2*weight + 1)*z*z + 8*E)
        observed = center_norm + (weight - 1) * (i - k) * z*z
        for q in prime_base:
            if q > cap:
                break
            if q == 2 or (k * delta * G) % q == 0:
                continue
            forward = -observed * pow(delta, -1, q) % q
            lag = forward - q if forward > q//2 and i + forward - q > k else forward
            a = (weight + 1)*(i + lag) - weight*k
            b = i + lag + k
            character = pow(a*b % q, (q - 1)//2, q)
            assert character == pow(H % q, (q - 1)//2, q)
            if character == q - 1:
                yield abs(lag), q, weight, lag


def certify(row, archive, executables, prime_base, audit):
    B, t, p = (row[key] for key in ("Endpoint", "Index", "UpperPrime"))
    U = triangle(B) - triangle(t)
    if not U:
        assert (B, t, p) == (1, 1, 2)
        return {"B": B, "reason": "the first prime sum is 2, above the target 1"}

    Y = triangle(t)
    W = Y + row["Above"]
    assert int(archive["lower_mass"]) == U and int(archive["target"]) == Y
    previous, following = sorted(archive["neighbors"], key=lambda entry: entry["lag"])
    assert int(previous["prime_mass"]) + p == W
    assert int(following["prime_mass"]) - following["q"] == W
    assert Y == int(row["Sum"]) and W - p < Y <= W

    primecount, primesum = executables
    k, i = (exact(primecount, x, "--gourdon") for x in (B, p))
    assert (k, i) == tuple(exact(primecount, x, "--deleglise-rivat") for x in (B, p))
    if audit:
        assert (U, W) == tuple(exact(primesum, x, "--deleglise_rivat") for x in (B, p))
    x, z = 2*t+1, 2*B+1
    E, G = W - Y, gcd(x, z)
    N, I, J = norm_value(B, p, k, i, U, W, 1)
    assert N == (2*i-k)*z*z - (i+k)*x*x - 8*k*E
    weighted = list(options(x, z, k, i, E, N, prime_base, 4, 997))
    if not E:
        assert B == 9 and not weighted
        return {"B": B, "p": p, "k": k, "i": i, "center_gcd": G, "overshoot": E}
    assert weighted
    candidates = [(radius, q, weight, lag) for radius, q, weight, lag in weighted if weight == 1]
    choices = {"smallest_lag_among_weights_1_to_4": min(weighted)}
    odd = []
    for candidate in weighted:
        _, q, weight, lag = candidate
        corrected = N + (weight - 1) * (i-k) * z*z + lag * ((weight + 1) * z*z - x*x)
        if valuation(corrected, q) % 2:
            odd.append(candidate)
    if odd:
        choices["odd_valuation_among_weights_1_to_4"] = min(odd)
    if candidates:
        choices["smallest_lag_with_weight_1"] = min(candidates)
    actual_witnesses = {}
    for label, (_, q, weight, lag) in choices.items():
        endpoint, shift = endpoint_at_lag(p, lag, prime_base)
        n = i + lag
        assert n > k
        if audit:
            assert exact(primecount, endpoint, "--gourdon") == n
            assert exact(primesum, endpoint, "--deleglise_rivat") == W + shift
        raw, area, block_area = norm_value(B, endpoint, k, n, U, W + shift, weight)
        corrected = raw + 8*k*shift
        a = (weight + 1)*n - weight*k
        b = n + k
        assert corrected == a*z*z - b*x*x - 8*k*E
        assert corrected % q == 0 and pow(a*b % q, (q - 1)//2, q) == q - 1 and G % q
        actual_witnesses[label] = {
            "lag": lag, "prime_endpoint": endpoint, "rank": n,
            "weight": weight, "modulus": q, "valuation_of_norm_value": valuation(corrected, q),
            "area": str(area), "interval_area": str(block_area), "signed_sum_shift": shift,
            "corrected_norm_value": str(corrected),
        }
    return {
        "B": B, "p": p, "k": k, "i": i, "center_gcd": G, "overshoot": E,
        "upper_area": str(I), "interval_area": str(J),
        "witnesses": actual_witnesses,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--primecount", type=Path, default=WORK/"primecount-9.1"/"primecount.exe")
    parser.add_argument("--primesum", type=Path, default=WORK/"primesum-1.8"/"primesum.exe")
    parser.add_argument("--audit", action="store_true", help="recompute prime sums and shifted ranks")
    parser.add_argument("--output", type=Path, default=HERE/"rank_norms.json")
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()

    rows = read(CATALOG)["all_triangular_nonprime_pairs"]
    neighbor_archive = {row["B"]: row for row in read(WITNESSES)["records"]}
    base = sieve(isqrt(max(row["UpperPrime"] for row in rows) + 65_536))
    executables = args.primecount.resolve(), args.primesum.resolve()
    records = [
        certify(row, neighbor_archive[row["Endpoint"]], executables, base, args.audit)
        for row in rows
    ]
    misses = [row for row in records if row.get("witnesses")]
    entry = [row["witnesses"]["smallest_lag_among_weights_1_to_4"] for row in misses]
    ones = [row["witnesses"]["smallest_lag_with_weight_1"] for row in misses
            if "smallest_lag_with_weight_1" in row["witnesses"]]
    odd = [row["witnesses"]["odd_valuation_among_weights_1_to_4"] for row in misses
           if "odd_valuation_among_weights_1_to_4" in row["witnesses"]]
    summary = {
        "lower_records": len(records), "witnessed_misses": len(misses),
        "witnessed_at_center_rank": sum(not row["lag"] for row in entry),
        "witnessed_using_weight_1": len(ones),
        "largest_absolute_lag_using_weight_1": max(abs(row["lag"]) for row in ones),
        "largest_modulus_using_weight_1": max(row["modulus"] for row in ones),
        "largest_absolute_lag": max(abs(row["lag"]) for row in entry),
        "largest_modulus": max(row["modulus"] for row in entry),
        "witnesses_with_odd_prime_valuation": sum(row["valuation_of_norm_value"] % 2 for row in entry),
        "misses_with_some_odd_valuation_witness": len(odd),
        "largest_absolute_lag_for_odd_valuation": max(abs(row["lag"]) for row in odd),
        "largest_modulus_for_odd_valuation": max(row["modulus"] for row in odd),
    }
    result = {"summary": summary, "records": records}
    if args.write:
        args.output.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    else:
        assert read(args.output) == result
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
