"""Reproduce the new upper bracket by sweeping from the previous verified one."""

import argparse
import ctypes as ct
import json
from math import log
from pathlib import Path
import subprocess

from verify_rank_blocks import HERE, U64, load_libraries, state_for_value, tri


class Snapshot(ct.Structure):
    _fields_ = [(name, U64) for name in ("count", "high", "low")]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--research-root", type=Path, default=Path.cwd())
    parser.add_argument("--previous-upper", type=Path)
    parser.add_argument("--previous-coverage", type=Path)
    parser.add_argument("--frontier-result", type=Path, default=HERE / "rank_blocks_result.json")
    parser.add_argument("--output", type=Path, default=HERE / "upper_from_previous_result.json")
    parser.add_argument("--dll-dir", type=Path, action="append", default=[])
    parser.add_argument("--audit-lmo", action="store_true")
    for name in ("segment-library", "gap-library", "primesieve-library", "primesum", "primecount"):
        parser.add_argument("--" + name, type=Path, required=True)
    options = parser.parse_args()
    preceding_directory = options.research_root / "excesso-zero-nov29/cobertura"
    previous_upper = options.previous_upper or preceding_directory / "upper.json"
    previous_coverage = options.previous_coverage or preceding_directory / "coverage.json"

    previous = json.loads(previous_upper.read_text())
    start = previous["first_upper"]
    start_value = int(previous["first_sum_above"])
    extension = json.loads(options.frontier_result.read_text())
    cut = extension["frontier_interval"][1]
    value = int(extension["frontier_final_nonprime_sum"])
    wanted = value + 1
    guess = start + round((wanted - start_value) * log(start) / start)
    summation, gaps, sieve = load_libraries(options.dll_dir, options.segment_library,
                                          options.gap_library, options.primesieve_library)
    scan = summation.scan_prime_prefixes
    scan.argtypes = [U64, ct.POINTER(U64), ct.c_size_t, ct.POINTER(Snapshot)]
    snapshot = Snapshot()
    if scan(start, ct.byref(U64(guess)), 1, ct.byref(snapshot)) != 0:
        raise ArithmeticError("Prime sum over the segment failed.")
    delta = wanted - start_value - ((snapshot.high << 64) | snapshot.low)
    bracket = gaps.bracket_prime
    bracket.argtypes = [U64, ct.c_int, U64, U64, *([ct.POINTER(U64)] * 3)]
    hit, below, above = U64(), U64(), U64()
    if bracket(guess, int(delta > 0), *divmod(abs(delta), 1 << 64),
               ct.byref(hit), ct.byref(below), ct.byref(above)) != 0:
        raise ArithmeticError("Prime bracket failed.")
    left, right = wanted - below.value, wanted + above.value
    if right - left != hit.value or not left <= value < right:
        raise ArithmeticError("Bracket does not enclose the cutoff.")
    primesum = options.primesum.resolve()
    algorithms = ["deleglise_rivat", "lmo"] if options.audit_lmo else ["deleglise_rivat"]
    direct_checks = {}
    for algorithm in algorithms:
        direct_sums = [int(subprocess.check_output([str(primesum), str(bound), f"--{algorithm}", "-t1"]))
                       for bound in (hit.value - 1, hit.value)]
        if direct_sums != [left, right]:
            raise ArithmeticError(f"Direct prime sums from {algorithm} disagree with the segment.")
        direct_checks[f"direct_prime_sums_{algorithm}"] = [str(total) for total in direct_sums]

    primecount = options.primecount.resolve()
    counts = {algorithm: int(subprocess.check_output([str(primecount), str(cut), algorithm, "-t1"]))
              for algorithm in ("--gourdon", "--deleglise-rivat")}
    old_count = json.loads(previous_coverage.read_text())
    expected_count = old_count["prime_count_at_end"] + extension["independent_gap_algorithm"]["primes"]
    if set(counts.values()) != {expected_count}:
        raise ArithmeticError("Direct prime counts disagree with the scanned interval.")

    sieve.primesieve_count_primes.argtypes = [U64, U64]
    sieve.primesieve_count_primes.restype = U64
    index, residual = state_for_value(value)
    first_triangular = tri(index + (residual == 0))
    next_lower = cut + 1 + sieve.primesieve_count_primes(cut + 1, cut + 1)
    first_nonprime = value + next_lower
    result = {
        "cut": cut,
        "nonprime_value": str(value),
        "first_upper": hit.value,
        "preceding_sum": str(left),
        "first_sum_above": str(right),
        **direct_checks,
        "direct_prime_counts": counts,
        "first_triangular_above": str(first_triangular),
        "first_nonprime_above": str(first_nonprime),
        "inclusive_value_bound": str(max(first_triangular, first_nonprime, right) - 1),
        "anchor_prime": start,
        "probe_cutoff": guess,
        "primes_between_anchor_and_probe": snapshot.count,
    }
    options.output.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
