"""Audit continuity, compare the full independent scan, and certify the value bound."""

import argparse
import json
from math import isqrt
from pathlib import Path
import sys


HERE = Path(__file__).resolve().parent
EARLIER = HERE.parents[1] / "conjectura-nov29"
UPPER = EARLIER / "cruzamentos-triangulares-primos"
sys.path.insert(0, str(UPPER))

from compare import check_certificate  # noqa: E402
from verify import ceiling, save, triangle  # noqa: E402


def load(path):
    return json.loads(path.read_text(encoding="utf-8-sig"))


def first_prime_after(cutoff):
    # A fixed finite search suffices for the recorded cutoff.
    end = cutoff + 1000
    limit = isqrt(end)
    marked = bytearray(limit + 1)
    for q in range(2, isqrt(limit) + 1):
        if not marked[q]:
            start = q * q
            marked[start::q] = b"\x01" * (1 + (limit - start) // q)
    primes = [q for q in range(2, limit + 1) if not marked[q]]
    first_odd = (cutoff + 1) | 1
    for n in range(first_odd, end + 1, 2):
        for q in primes:
            if q * q > n:
                return n
            if n % q == 0:
                break
        else:
            return n
    raise ValueError(f"No successor prime after {cutoff} through {end}.")


def audit(scan_path, independent_path):
    previous = load(EARLIER / "fronte-47" / "certificate.json")
    for filename in ("upper-frontier.json", "continuation-267.json",
                     "continuation-2684.json", "continuation-2690.json"):
        part = load(UPPER / filename)
        check_certificate(part, previous)
        assert not part["hits"], filename
        previous = part
    prior_summary = load(UPPER / "summary-2690.json")
    recorded_prior_mass = (triangle(ceiling(previous["end_sum"])) - 1
                           if previous["certified_segments"][-1]["filtered"]["slack"]
                           else previous["end_sum"])
    assert prior_summary["inclusive_value_bound"] == recorded_prior_mass

    scan = load(scan_path)
    final = check_certificate(scan, previous)
    assert not scan["hits"]
    independent = load(independent_path)
    assert not independent["triangular_prime_sums"]
    start, stop = scan["interval"]
    assert (start, stop) == (independent["start_exclusive"], independent["end_inclusive"])
    assert scan["start_sum"] == int(independent["sum_at_start"])
    assert scan["end_sum"] == int(independent["sum_at_end"])
    assert scan["prime_prefixes"] == independent["primes_examined"]
    assert start == 269_000_000_000_000 and stop == 269_016_000_000_000

    successor = first_prime_after(stop)
    successor_sum = scan["end_sum"] + successor
    first_possible_t = ceiling(successor_sum)
    first_possible_value = triangle(first_possible_t)
    assert triangle(first_possible_t - 1) < successor_sum <= first_possible_value
    inclusive = first_possible_value - 1
    assert recorded_prior_mass < scan["end_sum"] < inclusive

    return {
        "start_exclusive": start,
        "end_inclusive": stop,
        "prime_prefixes_examined": scan["prime_prefixes"],
        "triangular_prime_prefixes": len(scan["hits"]),
        "last_prime": final["last"],
        "end_prime_sum": scan["end_sum"],
        "end_prime_rank": scan["end_rank"],
        "prime_successor": successor,
        "next_prime_sum": successor_sum,
        "first_triangular_index_at_or_above_next_prime_sum": first_possible_t,
        "first_triangular_value_at_or_above_next_prime_sum": first_possible_value,
        "prior_inclusive_value_bound": recorded_prior_mass,
        "inclusive_value_bound": inclusive,
        "increase_in_inclusive_value_bound": inclusive - recorded_prior_mass,
    }


def main():
    if not __debug__:
        raise RuntimeError("Run the auditor without disabling assertions.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scan", type=Path, default=HERE / "continuation-269016.json")
    parser.add_argument("--independent", type=Path, default=HERE / "segmented-269016.json")
    parser.add_argument("--output", type=Path)
    options = parser.parse_args()
    report = audit(options.scan, options.independent)
    print(json.dumps(report, indent=2))
    if options.output:
        save(options.output, report)


if __name__ == "__main__":
    main()
