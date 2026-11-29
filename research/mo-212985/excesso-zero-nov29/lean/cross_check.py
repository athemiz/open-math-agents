"""Independently check the new lower interval with a prime stream and square tests."""

from argparse import ArgumentParser
import json
from math import isqrt
from pathlib import Path
from subprocess import check_output
from time import perf_counter


HERE = Path(__file__).resolve().parent


def triangle(n):
    return n * (n + 1) // 2


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--primesum", required=True, type=Path)
    parser.add_argument("--primesieve", required=True, type=Path)
    args = parser.parse_args()
    primesum = args.primesum.resolve(strict=True)
    primesieve = args.primesieve.resolve(strict=True)
    manifest = json.loads((HERE / "manifest.json").read_bytes())
    start = manifest["start_exclusive"]
    end = manifest["end_inclusive"]
    began = perf_counter()

    direct = {}
    for endpoint, expected in ((start, manifest["start_prime_sum"]), (end, manifest["end_prime_sum"])):
        values = {algorithm: int(check_output([primesum, str(endpoint), algorithm, "-t1"]))
                  for algorithm in ("--deleglise_rivat", "--lmo")}
        if any(value != expected for value in values.values()):
            raise ValueError(f"Weighted endpoint mismatch at {endpoint}")
        direct[endpoint] = values

    # Check every genuine nonprime position by the discriminant, without the factor guide.
    raw = check_output([primesieve, str(start + 1), str(end), "-p", "-q", "-t1"])
    primes = list(map(int, raw.split()))
    if len(primes) != manifest["primes"] or primes != sorted(set(primes)):
        raise ValueError("Prime stream count or ordering mismatch")
    current = iter(primes)
    next_prime = next(current, end + 1)
    prime_sum = manifest["start_prime_sum"]
    nonprimes = 0
    boundaries = {part["end"]: part["prime_sum"] for part in manifest["parts"]}
    for cutoff in range(start + 1, end + 1):
        if cutoff == next_prime:
            prime_sum += cutoff
            next_prime = next(current, end + 1)
        else:
            nonprimes += 1
            discriminant = 8 * (triangle(cutoff) - prime_sum) + 1
            if isqrt(discriminant)**2 == discriminant:
                raise ValueError(f"Triangular nonprime prefix at {cutoff}")
        if cutoff in boundaries and prime_sum != boundaries[cutoff]:
            raise ValueError(f"Weighted boundary mismatch at {cutoff}")
    if prime_sum != manifest["end_prime_sum"] or triangle(end) - prime_sum != manifest["end_nonprime_sum"]:
        raise ValueError("Final prefix mismatch")

    record = {"start_exclusive": start, "end_inclusive": end, "weighted_endpoints": direct,
              "primes": len(primes), "nonprimes_checked": nonprimes, "triangular_hits": [],
              "elapsed_seconds": round(perf_counter() - began, 3)}
    (HERE / "cross_check.json").write_text(json.dumps(record, indent=2) + "\n", encoding="utf8")
    print(json.dumps(record, indent=2))


if __name__ == "__main__":
    main()
