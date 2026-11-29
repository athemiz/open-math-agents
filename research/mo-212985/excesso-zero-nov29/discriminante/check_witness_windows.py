"""Count and verify single-deletion local witnesses in the archived A154587 overlaps."""

import argparse
import json
from collections import Counter, defaultdict
from fractions import Fraction
from math import isqrt
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
SOURCE = ROOT / "auditoria_normas_a154587.json"
REPORT = Path(__file__).with_name("witness_windows.json")
WIDTH = 100_000
WITNESS_LIMIT = 997

# J. Sorenson and J. Webster, Math. Comp. 86 (2017), 985–1003.
# https://doi.org/10.1090/mcom/3134
MR_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
MR_LIMIT = 318_665_857_834_031_151_167_461


def sieve_interval(lo, hi, divisors):
    """List the primes in the closed interval [lo, hi]."""
    flags = bytearray(b"\x01") * (hi - lo + 1)
    for prime in divisors:
        if prime * prime > hi:
            break
        first = max(prime * prime, lo + (-lo % prime))
        if first <= hi:
            flags[first - lo :: prime] = bytes(1 + (hi - first) // prime)
    return [lo + i for i, flag in enumerate(flags) if flag and lo + i >= 2]


def base_primes(hi):
    # Sieve using all possible divisors. Redundant composite divisors do not
    # affect the result, and this step needs no precomputed prime table.
    return sieve_interval(2, hi, range(2, isqrt(hi) + 1))


def miller_rabin_prime(n):
    assert n < MR_LIMIT
    if n < 2:
        return False
    for prime in MR_BASES:
        if n % prime == 0:
            return n == prime

    odd_part, squarings = n - 1, 0
    while odd_part % 2 == 0:
        odd_part //= 2
        squarings += 1
    for base in MR_BASES:
        value = pow(base, odd_part, n)
        if value in (1, n - 1):
            continue
        for _ in range(squarings - 1):
            value = value * value % n
            if value == n - 1:
                break
        else:
            return False
    return True


def direct_witnesses(discriminant, prime_list, witness_primes):
    pairs = defaultdict(set)
    for q in prime_list:
        norm = discriminant - 8 * q
        assert norm > 0
        for ell in witness_primes:
            if norm % ell == 0 and norm % (ell * ell) != 0:
                if pow(8 * q, (ell - 1) // 2, ell) == ell - 1:
                    pairs[q].add(ell)
    return pairs


def progression_witnesses(discriminant, lo, hi, prime_set, witness_primes):
    pairs = defaultdict(set)
    for ell in witness_primes:
        squares = {r * r % ell for r in range((ell + 1) // 2)}
        if discriminant % ell in squares:
            continue
        modulus = ell * ell
        bad_lift = discriminant * pow(8, -1, modulus) % modulus
        first = lo + ((bad_lift - lo) % ell)
        for q in range(first, hi + 1, ell):
            if q % modulus != bad_lift and q in prime_set:
                pairs[q].add(ell)
    return pairs


def audit_overlap(row, divisors, witness_primes):
    p, b, y = (row[key] for key in ("p", "B", "Y"))
    assert miller_rabin_prime(p) and not miller_rabin_prime(b)
    assert y == b * (b + 1) // 2 - row["U"]
    discriminant = 8 * y + 1
    assert isqrt(discriminant) ** 2 != discriminant
    lo, hi = max(b, p - WIDTH) + 1, p - 1
    prime_list = sieve_interval(lo, hi, divisors)
    independent_primes = {n for n in range(lo, hi + 1) if miller_rabin_prime(n)}
    assert set(prime_list) == independent_primes

    direct = direct_witnesses(discriminant, prime_list, witness_primes)
    progressions = progression_witnesses(discriminant, lo, hi, independent_primes, witness_primes)
    assert direct == progressions and direct

    by_ell = Counter(ell for witnesses in direct.values() for ell in witnesses)
    multiplicity = Counter(len(witnesses) for witnesses in direct.values())
    multiplicity[0] = len(prime_list) - len(direct)
    nearest = max(direct)
    return {
        "Y": y,
        "p": p,
        "B": b,
        "D": discriminant,
        "lower_exclusive": lo - 1,
        "upper_exclusive": hi + 1,
        "primes_in_window": len(prime_list),
        "primes_with_witness": len(direct),
        "witness_percent": round(100 * len(direct) / len(prime_list), 6),
        "witness_pairs": sum(by_ell.values()),
        "nearest_witnessed_q": nearest,
        "nearest_witnessed_offset": p - nearest,
        "nearest_q_witnesses": sorted(direct[nearest]),
        "prime_counts_by_multiplicity": dict(sorted(multiplicity.items())),
        "prime_counts_by_witness_ell": dict(sorted(by_ell.items())),
    }


def audit():
    source = json.loads(SOURCE.read_text(encoding="utf-8"))
    archived_rows = source["rows"]
    assert len(archived_rows) == source["count"] == 13
    rows = [row for row in archived_rows if row["Y"] not in (5, 28)]
    assert len(rows) == 11
    divisors = base_primes(isqrt(max(row["p"] for row in rows)))
    witness_primes = [ell for ell in divisors if 2 < ell <= WITNESS_LIMIT]
    assert witness_primes == [ell for ell in range(3, WITNESS_LIMIT + 1) if miller_rabin_prime(ell)]
    results = [audit_overlap(row, divisors, witness_primes) for row in rows]
    prime_total = sum(row["primes_in_window"] for row in results)
    witness_total = sum(row["primes_with_witness"] for row in results)

    def density(row):
        return Fraction(row["primes_with_witness"], row["primes_in_window"])

    return {
        "source": SOURCE.relative_to(ROOT).as_posix(),
        "source_blob_sha": source["source_blob_sha"],
        "excluded_Y": [5, 28],
        "maximum_window_length": WIDTH,
        "maximum_witness_prime": WITNESS_LIMIT,
        "totals": {
            "overlaps": len(results),
            "primes_in_window": prime_total,
            "primes_with_witness": witness_total,
            "witness_percent": round(100 * witness_total / prime_total, 6),
            "witness_pairs": sum(row["witness_pairs"] for row in results),
        },
        "extreme_window_density_cutoffs": {
            "minimum_p": min(results, key=density)["p"],
            "maximum_p": max(results, key=density)["p"],
        },
        "rows": results,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare the recalculation to the saved JSON")
    args = parser.parse_args()
    result = audit()
    rendered = json.dumps(result, indent=2) + "\n"
    if args.check:
        assert REPORT.read_text(encoding="utf-8") == rendered
    else:
        REPORT.write_text(rendered, encoding="utf-8")
    print(json.dumps(result["totals"]))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run the verifier with assertions enabled.")
    main()
