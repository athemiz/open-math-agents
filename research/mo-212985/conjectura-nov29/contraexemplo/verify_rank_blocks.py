"""Check the rank-pruning proof kernel and benchmark against the preceding scanner."""

import argparse
from contextlib import ExitStack
import ctypes as ct
import json
from math import isqrt
import os
from pathlib import Path
import random
from statistics import median
import subprocess
from time import perf_counter


HERE = Path(__file__).resolve().parent
U64 = ct.c_uint64
Hit = ct.CFUNCTYPE(None, U64, U64)
NearHit = ct.CFUNCTYPE(None, U64, U64, ct.c_int64)


class State(ct.Structure):
    _fields_ = [(field, U64) for field in ("index", "residual", "primes", "rejected", "inspected")]


class GapState(ct.Structure):
    _fields_ = [(field, U64) for field in ("index", "residual", "primes")]


def tri(n):
    return n * (n + 1) // 2


def state_for_value(value):
    t = (isqrt(8 * value + 1) - 1) // 2
    t += tri(t) < value
    return t, tri(t) - value


def lower_sum_at(executable, n, algorithm="deleglise_rivat"):
    result = subprocess.check_output([str(executable), str(n), f"--{algorithm}", "-t1"])
    return tri(n) - int(result)


def anchor(executable, n):
    return state_for_value(lower_sum_at(executable, n))


def load_libraries(directories, *paths):
    with ExitStack() as stack:
        if os.name == "nt":
            for directory in directories:
                stack.enter_context(os.add_dll_directory(str(directory.resolve())))
        return [ct.CDLL(str(path.resolve())) for path in paths]


def exhaustive_reference(stop):
    flags = bytearray(b"\x01") * (stop + 1)
    flags[0:2] = b"\x00\x00"
    for p in range(2, isqrt(stop) + 1):
        if flags[p]:
            flags[p * p :: p] = bytes((stop - p * p) // p + 1)
    hits = []
    partial = 0
    for n in range(1, stop + 1):
        if flags[n]:
            continue
        partial += n
        index, residual = state_for_value(partial)
        if residual == 0:
            hits.append([n, index])
    return hits, state_for_value(partial), sum(flags)


def verify_modular(function):
    rng = random.Random(212985)
    cases = 0
    for _ in range(100_000):
        modulus = rng.randint(1, 10**13)
        if rng.randrange(3) == 0:
            modulus = rng.randrange(1, 100)
        a, b, high = (rng.randrange(modulus) for _ in range(3))
        count = rng.randrange(200)
        expected = any((a + i * b) % modulus <= high for i in range(count))
        actual = bool(function(count, modulus, a, b, high))
        assert actual == expected, (count, modulus, a, b, high)
        cases += 1
    for modulus in range(1, 20):
        for a in range(modulus):
            for b in range(modulus):
                for count in {0, 1, 2, max(1, modulus - 1), modulus, modulus + 1}:
                    residues = [(a + i * b) % modulus for i in range(count)]
                    if not residues:
                        assert not function(count, modulus, a, b, 0)
                        cases += 1
                        continue
                    least = min(residues)
                    assert function(count, modulus, a, b, least)
                    cases += 1
                    if least:
                        assert not function(count, modulus, a, b, least - 1)
                        cases += 1
    return cases


def scan(function, mode, start, stop, width, initial):
    state = State(*initial)
    hits = []

    @Hit
    def record(endpoint, index):
        hits.append([endpoint, index])

    ranks = U64()
    arguments = [start, stop, width]
    if mode != "buffer":
        arguments.append((U64 * width)())
    arguments.extend((ct.byref(state), record))
    if mode in ("rank", "buffer"):
        arguments.append(ct.byref(ranks))
    then = perf_counter()
    assert function(*arguments) == 0
    elapsed = perf_counter() - then
    blocks = state.rejected + state.inspected
    expected_blocks = (stop - start + width - 1) // width
    assert blocks >= expected_blocks
    assert mode == "buffer" or blocks == expected_blocks
    assert len(hits) == len({tuple(hit) for hit in hits})
    return {
        "seconds": elapsed,
        "end_anchor": (state.index, state.residual),
        "primes": state.primes,
        "rejected": state.rejected,
        "inspected": state.inspected,
        "ranks": ranks.value,
        "hits": sorted(hits),
    }


def scan_gaps(function, start, stop, initial):
    function.argtypes = [U64, U64, U64, ct.POINTER(GapState), NearHit]
    state = GapState(*initial)
    hits = []

    @NearHit
    def record(endpoint, index, diff):
        hits.append([endpoint, index, diff])

    then = perf_counter()
    assert function(start, stop, 0, ct.byref(state), record) == 0
    return {"seconds": perf_counter() - then, "end_anchor": (state.index, state.residual),
            "primes": state.primes, "hits": sorted(hits)}


def main():
    if not __debug__:
        raise RuntimeError("Run without -O.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--research-root", type=Path, default=Path.cwd())
    parser.add_argument("--catalog", type=Path)
    parser.add_argument("--scanner", type=Path, required=True)
    parser.add_argument("--dll-dir", type=Path, action="append", default=[])
    parser.add_argument("--primesum", type=Path)
    parser.add_argument("--gap-library", type=Path)
    parser.add_argument("--primesieve-library", type=Path)
    parser.add_argument("--quick", action="store_true")
    parser.add_argument("--output", type=Path, default=HERE / "rank_blocks_result.json")
    options = parser.parse_args()
    if not options.quick and not all((options.primesum, options.gap_library, options.primesieve_library)):
        parser.error("The full check requires --primesum, --gap-library and --primesieve-library.")
    lib, = load_libraries(options.dll_dir, options.scanner)
    args = [U64, U64, U64, ct.POINTER(U64), ct.POINTER(State), Hit]
    lib.scan_blocks.argtypes = args
    lib.scan_rank_blocks.argtypes = [*args, ct.POINTER(U64)]
    lib.scan_rank_buffer.argtypes = [U64, U64, U64, ct.POINTER(State), Hit, ct.POINTER(U64)]
    lib.has_small_residue.argtypes = [U64] * 5
    modular_cases = verify_modular(lib.has_small_residue)

    small = 320_000
    expected_hits, expected_anchor, expected_count = exhaustive_reference(small)
    for width in (1, 17, 2048, 8192, 32768, 131072):
        for function, mode in ((lib.scan_rank_blocks, "rank"), (lib.scan_rank_buffer, "buffer")):
            check = scan(function, mode, 0, small, width, (0, 0))
            assert check["hits"] == expected_hits
            assert check["end_anchor"] == expected_anchor
            assert check["primes"] == expected_count

    if options.quick:
        print(f"Verified {modular_cases:,} modular cases and every cutoff through {small:,}.")
        return

    gap, primesieve = load_libraries(options.dll_dir, options.gap_library, options.primesieve_library)
    primesieve.primesieve_count_primes.argtypes = [U64, U64]
    primesieve.primesieve_count_primes.restype = U64
    primesieve.primesieve_set_num_threads.argtypes = [ct.c_int]
    primesieve.primesieve_set_num_threads(1)
    primesum = options.primesum.resolve()
    catalog = options.catalog or options.research_root / "cobertura_36t.json"
    previous = json.loads(catalog.read_text())
    checked_hits = []
    for record in previous["all_triangular_nonprime_pairs"]:
        b, t = record["Endpoint"], record["Index"]
        if b <= small:
            continue
        lo, hi = b - 7_843, b + 40_567
        initial, final = anchor(primesum, lo), anchor(primesum, hi)
        baseline = scan(lib.scan_blocks, "reference", lo, hi, 2048, initial)
        assert baseline["end_anchor"] == final
        assert [b, t] in baseline["hits"]
        counts = {}
        for function, mode in ((lib.scan_rank_blocks, "rank"), (lib.scan_rank_buffer, "buffer")):
            check = scan(function, mode, lo, hi, 16384, initial)
            assert check["hits"] == baseline["hits"]
            assert check["end_anchor"] == final
            assert check["primes"] == baseline["primes"]
            counts[mode] = check["ranks"]
        checked_hits.append({"cutoff": b, "index": t, "ranks": counts})

    lo, hi = 45_500_000_000_000, 45_500_250_000_000
    initial, final = anchor(primesum, lo), anchor(primesum, hi)
    initial_sum = lower_sum_at(primesum, lo, "lmo")
    final_sum = lower_sum_at(primesum, hi, "lmo")
    assert state_for_value(initial_sum) == initial
    assert state_for_value(final_sum) == final
    configurations = {"reference-2048": (lib.scan_blocks, "reference", 2048)}
    for w in (2048, 4096, 8192, 16384, 32768, 65536, 131072):
        configurations[f"rank-{w}"] = (lib.scan_rank_blocks, "rank", w)
    for w in (16384, 32768, 65536):
        configurations[f"buffer-{w}"] = (lib.scan_rank_buffer, "buffer", w)
    runs = {name: [] for name in configurations}
    count_only = []
    for round_number in range(5):
        order = list(configurations)
        order = order[round_number:] + order[:round_number]
        for name in order:
            function, mode, width = configurations[name]
            result = scan(function, mode, lo, hi, width, initial)
            assert result["end_anchor"] == final
            runs[name].append(result)
        started = perf_counter()
        count = primesieve.primesieve_count_primes(lo + 1, hi)
        count_only.append(perf_counter() - started)
        assert count == runs["reference-2048"][0]["primes"]
    reference = runs["reference-2048"][0]
    assert all(r["primes"] == reference["primes"] and r["hits"] == reference["hits"]
               for results in runs.values() for r in results)
    gap_result = scan_gaps(gap.scan_near, lo, hi, initial)
    assert (gap_result["end_anchor"], gap_result["primes"]) == (final, reference["primes"])
    assert all(diff == 0 for _, _, diff in gap_result["hits"])
    assert [hit[:2] for hit in gap_result["hits"]] == reference["hits"]
    timings = {name: median(r["seconds"] for r in results) for name, results in runs.items()}
    timings["count_only"] = median(count_only)
    document = {
        "verified_modular_cases": modular_cases,
        "small_exhaustive_through": small,
        "small_exhaustive_hits": expected_hits,
        "larger_known_pairs": checked_hits,
        "frontier_interval": [lo, hi],
        "frontier_initial_anchor": initial,
        "frontier_final_anchor": final,
        "frontier_initial_nonprime_sum": str(initial_sum),
        "frontier_final_nonprime_sum": str(final_sum),
        "independent_gap_algorithm": gap_result,
        "count_only_seconds": count_only,
        "runs": runs,
        "median_seconds": timings,
    }
    options.output.write_text(json.dumps(document, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"prime_count": reference["primes"], "hits": reference["hits"],
                      "final_nonprime_sum": str(final_sum), "median_seconds": timings}, indent=2))


if __name__ == "__main__":
    main()
