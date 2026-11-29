"""Extend the contiguous frontier with two exact triangular-prefix scans."""

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import ctypes as ct
from hashlib import sha256
import json
from math import isqrt, log
import os
from pathlib import Path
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
from verify_rank_blocks import (
    Hit, State, U64, exhaustive_reference, load_libraries, scan, scan_gaps,
    state_for_value, tri, verify_modular,
)


def read(path):
    return json.loads(path.read_text(encoding="utf-8"))


def write(path, record):
    temp = path.with_suffix(".pending")
    temp.write_text(json.dumps(record, indent=2) + "\n", encoding="utf-8")
    temp.replace(path)


def write_certificate(path, record):
    segments = record.pop("segments")
    header = json.dumps(record, indent=2).removesuffix("\n}")
    rows = ",\n".join("    " + json.dumps(row, separators=(",", ":")) for row in segments)
    temp = path.with_suffix(".pending")
    temp.write_text(f'{header},\n  "segments": [\n{rows}\n  ]\n}}\n', encoding="utf-8")
    temp.replace(path)


def require(condition, detail):
    if not condition:
        raise ArithmeticError(detail)


def exact_state(record):
    index, residual = record["end_anchor"]
    return tri(index) - residual


def smallest_divisor(n):
    if n % 2 == 0:
        return 2
    for divisor in range(3, isqrt(n) + 1, 2):
        if n % divisor == 0:
            return divisor
    return None


class Audit:
    def __init__(self, options):
        previous_bytes = options.previous.read_bytes()
        self.previous = json.loads(previous_bytes)
        self.previous_digest = sha256(previous_bytes).hexdigest()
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
        self.rank.has_small_residue.argtypes = [U64] * 5
        self.bracket = self.gaps.bracket_prime
        self.bracket.argtypes = [U64, ct.c_int, U64, U64, *([ct.POINTER(U64)] * 3)]
        self.sieve.primesieve_count_primes.argtypes = [U64, U64]
        self.sieve.primesieve_count_primes.restype = U64
        self.start = self.previous["interval"][-1]
        self.start_value = int(self.previous["final_nonprime_sum"])
        prior_tail = self.previous["segments"][-1]
        require(self.start == prior_tail["interval"][-1], "Previous cut disagrees")
        require(self.start_value == int(prior_tail["end_sum"]), "Previous sum disagrees")
        if "rank" in prior_tail:
            self.compare(prior_tail["rank"], prior_tail["gap"])
            prior_anchor = prior_tail["rank"]["end_anchor"]
        else:
            prior_anchor = prior_tail["end_anchor"]
        require(list(state_for_value(self.start_value)) == prior_anchor,
                "Previous triangular state disagrees")
        require(max(map(int, self.previous["first_sequence_values_above_final_sum"].values())) - 1
                == int(self.previous["inclusive_value_bound"]), "Previous inclusive value bound disagrees")

    def integers(self, tool, endpoint, algorithm, threads=1):
        command = [str(tool), str(endpoint), algorithm, f"-t{threads}"]
        return int(subprocess.check_output(command, env=self.environment))

    def direct_lower(self, endpoint, algorithm, threads=1):
        return tri(endpoint) - self.integers(self.primesum, endpoint, algorithm, threads)

    def controls(self, width):
        count = verify_modular(self.rank.has_small_residue)
        small_start, small_stop = 10, 320_000
        hits, ending, primes = exhaustive_reference(small_stop)
        _, initial, initial_primes = exhaustive_reference(small_start)
        rank = scan(self.rank.scan_rank_buffer, "buffer", small_start, small_stop, width, initial)
        gap = scan_gaps(self.gaps.scan_near, small_start, small_stop, initial)
        self.compare(rank, gap)
        require(rank["hits"] == [hit for hit in hits if hit[0] > small_start] and
                rank["end_anchor"] == ending and rank["primes"] == primes - initial_primes,
                "Direct Eratosthenes control disagrees")

        candidate, index = 19_124_668_901_030, 18_804_014_192_964
        left = self.segment(candidate - 10_000, candidate, width)
        right = self.segment(candidate, candidate + 10_000, width)
        require(left["rank"]["hits"] == [[candidate, index]] and right["rank"]["hits"] == [],
                "Known large pair failed the segment boundary control")
        print(f"Verified {count:,} modular cases, exact decisions on ({small_start}, {small_stop}], "
              f"and inclusion at the large hit {candidate:,} only in the left segment.")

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
        last_bracket = self.previous["prime_prefix_bracket"]
        prior_end = last_bracket["terminal_prime"]
        prior_value = int(last_bracket["sum_at_terminal_prime"])
        guess = prior_end + round((target - prior_value) * log(prior_end) / prior_end)
        for _ in range(12):
            value = self.integers(self.primesum, guess, DR)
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
                "direct_sums": {DR: [str(v) for v in tested]}, "direct_prime_counts": counts}

    def finish(self, stop, segments):
        at, value, new_primes, hits, rows = self.start, self.start_value, 0, [], []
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
            rows.append({"interval": [lo, hi], "start_sum": segment["start_sum"],
                         "end_sum": segment["end_sum"], "end_anchor": segment["rank"]["end_anchor"],
                         "primes": segment["rank"]["primes"], "hits": segment["rank"]["hits"]})
        require(at == stop, "Segments do not reach the requested stop")
        direct_lower = {str(n): {DR: str(self.direct_lower(n, DR))} for n in (self.start, stop)}
        require(set(direct_lower[str(self.start)].values()) == {str(self.start_value)} and
                set(direct_lower[str(stop)].values()) == {str(value)}, "Direct lower sums disagree")
        counts = {str(n): {algorithm: self.integers(self.primecount, n, algorithm)
                           for algorithm in (COUNT_DR, GOURDON)} for n in (self.start, stop)}
        require(counts[str(self.start)] == self.previous["direct_prime_counts"][str(self.start)],
                "Initial counts disagree")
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
        while (next_nonprime_divisor := smallest_divisor(next_nonprime)) is None:
            next_nonprime += 1
        require(self.sieve.primesieve_count_primes(stop + 1, next_nonprime) == next_nonprime - stop - 1,
                "Successor nonprime's trial division disagrees with the sieve")
        upper = self.prime_bracket(value + 1)
        first = {"triangular": str(next_triangle), "nonprime_prefix": str(value + next_nonprime),
                 "prime_prefix": upper["sum_at_terminal_prime"]}
        require(all(int(candidate) > value for candidate in first.values()), "First values must exceed C(B)")
        earlier = self.previous["common_values_through_bound"]
        common = earlier + [int(hit["value"]) for hit in audited_hits
                            if hit["prime_prefix_bracket"]["target_is_prime_prefix"]]
        return {"interval": [self.start, stop], "previous_certificate_sha256": self.previous_digest,
                "previous_inclusive_value_bound": self.previous["inclusive_value_bound"],
                "positions": stop - self.start, "primes": new_primes, "nonprime_cutoffs": stop - self.start - new_primes,
                "initial_nonprime_sum": str(self.start_value), "final_nonprime_sum": str(value),
                "direct_nonprime_sums": direct_lower, "direct_prime_counts": counts,
                "triangular_nonprime_hits": audited_hits, "common_values_through_bound": common,
                "next_nonprime": next_nonprime, "next_nonprime_divisor": next_nonprime_divisor,
                "prime_prefix_bracket": upper,
                "first_sequence_values_above_final_sum": first,
                "inclusive_value_bound": str(max(map(int, first.values())) - 1), "segments": rows}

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
    parser.add_argument("--advance", type=int, default=1_000_000_000_000)
    parser.add_argument("--span", type=int, default=20_000_000_000)
    parser.add_argument("--width", type=int, default=131_072)
    parser.add_argument("--workers", type=int, default=8)
    parser.add_argument("--controls", action="store_true")
    parser.add_argument("--rescan", action="store_true")
    parser.add_argument("--output", type=Path)
    parser.add_argument("--checkpoint-dir", type=Path, default=HERE / "checkpoints")
    parser.add_argument("--previous", type=Path, default=HERE.parent / "novo-fronte/certificate.json")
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
    if args.width > 131_072:
        parser.error("The rank scanner supports widths up to 131072.")
    audit = Audit(args)
    if args.controls:
        audit.controls(args.width)
        return

    stop = audit.start + args.advance
    cuts = [*range(audit.start, stop, args.span), stop]
    records = {}
    begin = perf_counter()
    args.checkpoint_dir.mkdir(parents=True, exist_ok=True)
    with ThreadPoolExecutor(max_workers=args.workers) as pool:
        futures = {}
        for lo, hi in zip(cuts, cuts[1:]):
            path = args.checkpoint_dir / f"segment-{lo}-{hi}.json"
            if path.exists() and not args.rescan:
                segment = read(path)
                require(segment["interval"] == [lo, hi], "Saved segment endpoints disagree")
                require(segment["width"] == args.width, "Saved segment width disagrees")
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
    audit.audit_lmo(result)
    final_path = args.output or HERE / f"frontier-{stop}.json"
    write_certificate(final_path, result)
    print(f"{final_path} inclusive value {result['inclusive_value_bound']} "
          f"with {len(result['triangular_nonprime_hits'])} hits", flush=True)
    print(f"Independent LMO sums agree. Rescanned {len(futures)} segments in "
          f"{perf_counter() - begin:.2f} s.", flush=True)


if __name__ == "__main__":
    main()
