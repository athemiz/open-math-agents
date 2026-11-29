"""Extend the contiguous frontier with two exact triangular-prefix scans."""

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import ctypes as ct
import json
from math import log
import os
from pathlib import Path
from statistics import median
import subprocess
import sys
from time import perf_counter


HERE = Path(__file__).resolve().parent
WORK = HERE.parents[1]
PRIOR = HERE.parent / "contraexemplo"
BIN = WORK / "msys-crivo/ucrt64/bin"
MASK = (1 << 64) - 1
DR = "--deleglise_rivat"
LMO = "--lmo"
COUNT_DR = "--deleglise-rivat"
GOURDON = "--gourdon"

sys.path.insert(0, str(PRIOR))
from verify_rank_blocks import Hit, State, U64, load_libraries, scan, scan_gaps, state_for_value, tri


def read(path):
    return json.loads(path.read_text(encoding="utf-8"))


def write(path, record):
    temp = path.with_suffix(".pending")
    temp.write_text(json.dumps(record, indent=2) + "\n", encoding="utf-8")
    temp.replace(path)


def require(condition, detail):
    if not condition:
        raise ArithmeticError(detail)


def exact_state(record):
    index, residual = record["end_anchor"]
    return tri(index) - residual


class Audit:
    def __init__(self, options):
        self.previous = read(PRIOR / "upper_from_previous_result.json")
        self.previous_scan = read(PRIOR / "rank_blocks_result.json")
        self.primesum = options.primesum.resolve()
        self.primecount = options.primecount.resolve()
        self.lmo_threads = options.lmo_threads
        self.environment = dict(os.environ)
        directories = [path for path in [BIN, *options.dll_dir] if path.is_dir()]
        self.environment["PATH"] = os.pathsep.join([*(str(path.resolve()) for path in directories),
                                                    os.environ["PATH"]])
        self.rank, self.gaps, self.sieve = load_libraries(
            directories, options.rank_library, options.gap_library, options.primesieve_library,
        )
        self.rank.scan_rank_buffer.argtypes = [U64, U64, U64, ct.POINTER(State), Hit, ct.POINTER(U64)]
        self.bracket = self.gaps.bracket_prime
        self.bracket.argtypes = [U64, ct.c_int, U64, U64, *([ct.POINTER(U64)] * 3)]
        self.sieve.primesieve_count_primes.argtypes = [U64, U64]
        self.sieve.primesieve_count_primes.restype = U64
        self.start = self.previous["cut"]
        self.start_value = int(self.previous["nonprime_value"])
        require(self.start == self.previous_scan["frontier_interval"][-1], "Previous cut disagrees")
        require(self.start_value == int(self.previous_scan["frontier_final_nonprime_sum"]),
                "Previous sum disagrees")
        require(list(state_for_value(self.start_value)) == self.previous_scan["frontier_final_anchor"],
                "Previous triangular state disagrees")

    def integers(self, tool, endpoint, algorithm, threads=1):
        command = [str(tool), str(endpoint), algorithm, f"-t{threads}"]
        return int(subprocess.check_output(command, env=self.environment))

    def direct_lower(self, endpoint, algorithm, threads=1):
        return tri(endpoint) - self.integers(self.primesum, endpoint, algorithm, threads)

    def benchmark(self, stop):
        start = self.start
        initial = state_for_value(self.start_value)
        gap = scan_gaps(self.gaps.scan_near, start, stop, initial)
        check = {"interval": [start, stop], "gap": gap, "rank_runs": {}}
        for width in (16_384, 32_768, 65_536, 131_072):
            runs = [scan(self.rank.scan_rank_buffer, "buffer", start, stop, width, initial) for _ in range(3)]
            for run in runs:
                self.compare(run, gap)
            check["rank_runs"][str(width)] = {
                "median_seconds": median(run["seconds"] for run in runs), "runs": runs,
            }
        write(HERE / "benchmark.json", check)

    @staticmethod
    def compare(rank, gap):
        require(rank["end_anchor"] == gap["end_anchor"], "Scanner triangular states disagree")
        require(rank["primes"] == gap["primes"], "Scanner prime counts disagree")
        require([(b, t, 0) for b, t in rank["hits"]] == [tuple(hit) for hit in gap["hits"]],
                "Scanner hits disagree")

    def segment(self, lo, hi, width):
        start_value = self.direct_lower(lo, DR)
        if lo == self.start:
            require(start_value == self.start_value, "Starting sum disagrees with the official checkpoint")
        state = state_for_value(start_value)
        rank = scan(self.rank.scan_rank_buffer, "buffer", lo, hi, width, state)
        gap = scan_gaps(self.gaps.scan_near, lo, hi, state)
        self.compare(rank, gap)
        end_value = exact_state(rank)
        require(end_value == self.direct_lower(hi, DR), "Ending sum disagrees with direct primesum")
        return {"interval": [lo, hi], "start_sum": str(start_value), "end_sum": str(end_value),
                "width": width, "rank": rank, "gap": gap}

    def prime_bracket(self, target):
        prior_end = self.previous["first_upper"]
        prior_value = int(self.previous["first_sum_above"])
        guess = prior_end + round((target - prior_value) * log(prior_end) / prior_end)
        probes = []
        for _ in range(12):
            value = self.integers(self.primesum, guess, DR)
            probes.append({"endpoint": guess, "prime_sum": str(value)})
            delta = target - value
            if abs(delta) <= guess * 2_500_000:
                break
            guess += round(delta * log(guess) / guess)
        else:
            raise ArithmeticError("Could not locate a local prime-prefix scan window")

        hit, below, above = U64(), U64(), U64()
        magnitude = abs(delta)
        status = self.bracket(guess, int(delta > 0), magnitude >> 64, magnitude & MASK,
                              ct.byref(hit), ct.byref(below), ct.byref(above))
        left, right = target - below.value, target + above.value
        require(status == 0 and left < target <= right and right - left == hit.value,
                f"Could not bracket {target}: {status}")
        tested = [self.integers(self.primesum, n, DR) for n in (hit.value - 1, hit.value)]
        require(tested == [left, right], "Direct prime prefix disagreement from Deléglise–Rivat")
        counts = {algorithm: [self.integers(self.primecount, n, algorithm)
                              for n in (hit.value - 1, hit.value)] for algorithm in (COUNT_DR, GOURDON)}
        require(counts[COUNT_DR] == counts[GOURDON] and counts[GOURDON][1] - counts[GOURDON][0] == 1,
                "Direct prime counts disagree at the terminal prime")
        return {"target": str(target), "terminal_prime": hit.value, "preceding_sum": str(left),
                "sum_at_terminal_prime": str(right), "target_is_prime_prefix": target == right,
                "direct_sums": {DR: [str(v) for v in tested]}, "direct_prime_counts": counts,
                "probes": probes}

    def finish(self, stop, segments):
        at, value, new_primes, hits = self.start, self.start_value, 0, []
        for segment in segments:
            lo, hi = segment["interval"]
            require(lo == at and hi > lo and int(segment["start_sum"]) == value,
                    "Segments do not join at the same checkpoint")
            self.compare(segment["rank"], segment["gap"])
            at = hi
            value = int(segment["end_sum"])
            require(exact_state(segment["rank"]) == value, "Segment ending sum disagrees with its state")
            new_primes += segment["rank"]["primes"]
            hits.extend(segment["rank"]["hits"])
        require(at == stop, "Segments do not reach the requested stop")
        direct_lower = {str(n): {DR: str(self.direct_lower(n, DR))} for n in (self.start, stop)}
        require(set(direct_lower[str(self.start)].values()) == {str(self.start_value)} and
                set(direct_lower[str(stop)].values()) == {str(value)}, "Direct lower sums disagree")
        counts = {str(n): {algorithm: self.integers(self.primecount, n, algorithm)
                           for algorithm in (COUNT_DR, GOURDON)} for n in (self.start, stop)}
        require(counts[str(self.start)] == self.previous["direct_prime_counts"], "Initial counts disagree")
        require(set(counts[str(stop)].values()) == {counts[str(self.start)][GOURDON] + new_primes},
                "Direct counts disagree with scans")

        audited_hits = []
        for lo, index in hits:
            target = tri(index)
            require(self.direct_lower(lo, DR) == target,
                    f"Candidate {lo} fails direct lower sum audit")
            require(self.sieve.primesieve_count_primes(lo, lo) == 0, f"Candidate cutoff {lo} is prime")
            audited_hits.append({"nonprime_cut": lo, "triangular_index": index, "value": str(target),
                                 "prime_prefix_bracket": self.prime_bracket(target)})
        index, residual = state_for_value(value)
        next_triangle = tri(index + (residual == 0))
        next_nonprime = stop + 1
        while self.sieve.primesieve_count_primes(next_nonprime, next_nonprime):
            next_nonprime += 1
        upper = self.prime_bracket(value + 1)
        first = {"triangular": str(next_triangle), "nonprime_prefix": str(value + next_nonprime),
                 "prime_prefix": upper["sum_at_terminal_prime"]}
        require(all(int(candidate) > value for candidate in first.values()), "First values must exceed C(B)")
        earlier = read(WORK / "excesso-zero-nov29/cobertura/coverage.json")["common_values"]
        common = earlier + [int(hit["value"]) for hit in audited_hits
                            if hit["prime_prefix_bracket"]["target_is_prime_prefix"]]
        return {"interval": [self.start, stop], "previous_inclusive_value_bound": self.previous["inclusive_value_bound"],
                "positions": stop - self.start, "primes": new_primes, "nonprime_cutoffs": stop - self.start - new_primes,
                "initial_nonprime_sum": str(self.start_value), "final_nonprime_sum": str(value),
                "direct_nonprime_sums": direct_lower, "direct_prime_counts": counts,
                "triangular_nonprime_hits": audited_hits, "common_values_through_bound": common,
                "next_nonprime": next_nonprime, "prime_prefix_bracket": upper,
                "first_sequence_values_above_final_sum": first,
                "inclusive_value_bound": str(max(map(int, first.values())) - 1), "segments": segments}

    def audit_lmo(self, result):
        hits = result["triangular_nonprime_hits"]
        lower = {int(endpoint): methods[DR] for endpoint, methods in result["direct_nonprime_sums"].items()}
        lower.update({hit["nonprime_cut"]: hit["value"] for hit in hits})
        brackets = [result["prime_prefix_bracket"], *(hit["prime_prefix_bracket"] for hit in hits)]
        upper = {n for bracket in brackets for n in (bracket["terminal_prime"] - 1, bracket["terminal_prime"])}
        with ThreadPoolExecutor(max_workers=2) as pool:
            futures = {n: pool.submit(self.integers, self.primesum, n, LMO, self.lmo_threads)
                       for n in lower.keys() | upper}
            sums = {n: future.result() for n, future in futures.items()}
        for n, expected in lower.items():
            require(str(tri(n) - sums[n]) == expected, f"LMO lower sum disagrees at {n}")
        for n, methods in result["direct_nonprime_sums"].items():
            methods[LMO] = lower[int(n)]
        for hit in hits:
            hit["direct_nonprime_sum_lmo"] = lower[hit["nonprime_cut"]]
        for bracket in brackets:
            p = bracket["terminal_prime"]
            tested = [str(sums[p - 1]), str(sums[p])]
            require(tested == bracket["direct_sums"][DR], f"LMO prime-prefix sum disagrees at {p}")
            bracket["direct_sums"][LMO] = tested


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--advance", type=int, default=200_000_000_000)
    parser.add_argument("--span", type=int, default=20_000_000_000)
    parser.add_argument("--width", type=int, default=131_072)
    parser.add_argument("--workers", type=int, default=6)
    parser.add_argument("--benchmark", action="store_true")
    parser.add_argument("--rescan", action="store_true")
    parser.add_argument("--output", type=Path)
    parser.add_argument("--audit-lmo", action="store_true")
    parser.add_argument("--lmo-threads", type=int, default=4)
    parser.add_argument("--rank-library", type=Path, default=PRIOR / "rank_blocks.dll")
    parser.add_argument("--gap-library", type=Path, default=BIN / "distancias-lacunas.dll")
    parser.add_argument("--primesieve-library", type=Path, default=BIN / "libprimesieve.dll")
    parser.add_argument("--primesum", type=Path, default=WORK / "primesum-1.8/primesum.exe")
    parser.add_argument("--primecount", type=Path, default=WORK / "primecount-9.1/primecount.exe")
    parser.add_argument("--dll-dir", type=Path, action="append", default=[])
    args = parser.parse_args()
    if not __debug__:
        parser.error("Run without -O so the reused scanners execute their checks.")
    if min(args.advance, args.span, args.width, args.workers, args.lmo_threads) <= 0:
        parser.error("Advance, span, width and worker counts must be positive.")
    audit = Audit(args)
    if args.benchmark:
        audit.benchmark(audit.start + 1_000_000_000)
        return

    stop = audit.start + args.advance
    cuts = [*range(audit.start, stop, args.span), stop]
    records = {}
    begin = perf_counter()
    with ThreadPoolExecutor(max_workers=args.workers) as pool:
        futures = {}
        for lo, hi in zip(cuts, cuts[1:]):
            path = HERE / f"segment-{lo}-{hi}.json"
            if path.exists() and not args.rescan:
                segment = read(path)
                require(segment["interval"] == [lo, hi], "Saved segment endpoints disagree")
                records[lo] = segment
            else:
                futures[pool.submit(audit.segment, lo, hi, args.width)] = (lo, path)
        for future in as_completed(futures):
            lo, path = futures[future]
            segment = future.result()
            write(path, segment)
            records[lo] = segment
            print(f"Completed {segment['interval']} in {segment['rank']['seconds']:.3f} s rank and "
                  f"{segment['gap']['seconds']:.3f} s gap, {len(segment['rank']['hits'])} hits", flush=True)

    result = audit.finish(stop, [records[lo] for lo in cuts[:-1]])
    result["this_run_wall_seconds"] = perf_counter() - begin
    result["segments_rescanned_in_this_run"] = len(futures)
    final_path = args.output or HERE / f"frontier-{stop}.json"
    write(final_path, result)
    print(f"{final_path} inclusive value {result['inclusive_value_bound']} "
          f"with {len(result['triangular_nonprime_hits'])} hits", flush=True)
    if args.audit_lmo:
        audit.audit_lmo(result)
        result["this_run_wall_seconds"] = perf_counter() - begin
        write(final_path, result)
        print("Independent LMO sums agree", flush=True)


if __name__ == "__main__":
    main()
