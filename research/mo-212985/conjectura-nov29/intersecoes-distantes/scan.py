"""Replay contiguous intervals of prime ranks using two exact comparison loops."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from ctypes import CDLL, POINTER, byref, c_int
from functools import lru_cache
from importlib.util import module_from_spec, spec_from_file_location
import json
from math import isqrt
import os
from pathlib import Path
import subprocess


HERE = Path(__file__).resolve().parent
WORK = HERE.parents[1]
NATIVE = HERE.parent / "intervalos-de-razao"
spec = spec_from_file_location("rank_comparisons", NATIVE / "check.py")
comparison = module_from_spec(spec)
spec.loader.exec_module(comparison)
Point, Result, U = comparison.Point, comparison.Result, comparison.U


def integer_output(binary, *arguments):
    return int(subprocess.check_output([str(binary), *map(str, arguments)], text=True))


class Counters:
    def __init__(self, primesum, primecount, primesieve, dll_dir, check_anchors, library):
        self.primesum = primesum
        self.primecount = primecount
        self.primesieve = primesieve
        self.dll_directory = os.add_dll_directory(str(dll_dir)) if dll_dir is not None else None
        self.library = CDLL(str(library))
        self.library.walk.argtypes = [POINTER(Point), U, c_int, POINTER(Result)]
        self.library.walk.restype = c_int
        self.library.gap_walk.argtypes = [POINTER(Point), U, POINTER(Result)]
        self.library.gap_walk.restype = c_int
        self.check_anchors = check_anchors

    @lru_cache(maxsize=2048)
    def prime_sum(self, cutoff):
        return integer_output(self.primesum, cutoff, "--deleglise_rivat", "-t1")

    @lru_cache(maxsize=1024)
    def prime_count(self, cutoff):
        return integer_output(self.primecount, cutoff, "--gourdon", "-t1")

    def nonprime_sum(self, cutoff):
        return cutoff * (cutoff + 1) // 2 - self.prime_sum(cutoff)

    def next_prime(self, cutoff):
        return integer_output(self.primesieve, 1, cutoff, "--nth-prime", "--quiet")

    def previous_prime(self, cutoff):
        width = 1000
        while True:
            primes = subprocess.check_output(
                [str(self.primesieve), str(max(2, cutoff - width)), str(cutoff - 1),
                 "--print", "--quiet"], text=True).split()
            if primes:
                return int(primes[-1])
            width *= 2

    def check_prefix(self, p, rank, mass):
        if self.check_anchors:
            assert integer_output(self.primesum, p, "--lmo", "-t1") == mass
            assert integer_output(self.primecount, p, "--deleglise-rivat", "-t1") == rank

    def lower_even(self, mass):
        # Find the last even cutoff whose mass is at most the prime prefix.
        # All positive even cutoffs here are nonprime. A discrete Newton step
        # is an estimate only. The exact adjacent-even inequalities certify
        # the result, with an ordinary bisection fallback.
        b = (isqrt(8 * mass + 1) - 1) // 2
        b -= b % 2
        for _ in range(24):
            c = self.nonprime_sum(b)
            if c <= mass < self.nonprime_sum(b + 2):
                return b, c
            adjustment = (mass - c) // b
            b += 2 * (adjustment // 2)
            if adjustment in (0, 1):
                b += 2
        low, high = 2, 2 * b
        while self.nonprime_sum(high) <= mass:
            high *= 2
        while high - low > 2:
            mid = ((high + low) // 4) * 2
            if self.nonprime_sum(mid) <= mass:
                low = mid
            else:
                high = mid
        return low, self.nonprime_sum(low)

    def anchor(self, first_p, hint=None):
        mass = self.prime_sum(first_p)
        rank = self.prime_count(first_p)
        if hint is None:
            b, lower_mass = self.lower_even(mass)
        else:
            b = hint
            lower_mass = self.nonprime_sum(b)
            assert lower_mass == mass
        j = b - self.prime_count(b)
        self.check_prefix(first_p, rank, mass)
        self.check_prefix(b, b - j, b * (b + 1) // 2 - lower_mass)
        return Point.create(rank, j, first_p, b, mass, mass - lower_mass)

    def evaluate(self, start, steps, methods):
        outs = []
        if "gap" in methods:
            outs.append(comparison.gap_walk(self.library, start, steps))
        if "merge" in methods:
            outs.append(comparison.walk(self.library, start, steps, 1))
        out = outs[0]
        for other in outs[1:]:
            assert out.last.record() == other.last.record()
            assert (out.equal, out.first_equal_i, out.first_equal_j, out.closest) == (
                other.equal, other.first_equal_i, other.first_equal_j, other.closest)
        return out

    def range_report(self, first, last, methods, exact_start=None):
        first_p = self.next_prime(first - 1)
        last_p = self.previous_prime(last + 1)
        start = self.anchor(first_p, exact_start)
        final_rank = self.prime_count(last_p)
        steps = final_rank - start.i
        if steps < 0:
            raise ValueError("range has no primes")
        out = self.evaluate(start, steps, methods)
        end = out.last.record()
        assert end["i"] == final_rank and end["p"] == last_p
        assert end["P"] == self.prime_sum(last_p)
        assert end["C"] == self.nonprime_sum(end["b"])
        assert end["j"] == end["b"] - self.prime_count(end["b"])
        assert end["C"] - end["b"] < end["P"] <= end["C"]
        self.check_prefix(last_p, final_rank, end["P"])
        self.check_prefix(end["b"], end["b"] - end["j"], self.prime_sum(end["b"]))
        intersections = []
        current_start, current_out = start, out
        for hit_number in range(out.equal):
            hit_i, hit_j = current_out.first_equal_i, current_out.first_equal_j
            at_hit = self.evaluate(current_start, hit_i - current_start.i, methods).last.record()
            assert (at_hit["i"], at_hit["j"], at_hit["difference"]) == (hit_i, hit_j, 0)
            assert at_hit["P"] == self.prime_sum(at_hit["p"]) == self.nonprime_sum(at_hit["b"])
            assert at_hit["i"] == self.prime_count(at_hit["p"])
            assert at_hit["j"] == at_hit["b"] - self.prime_count(at_hit["b"])
            square = 8 * at_hit["P"] + 1
            at_hit["square_floor"] = isqrt(square)
            at_hit["square_remainder"] = square - at_hit["square_floor"]**2
            self.check_prefix(at_hit["p"], at_hit["i"], at_hit["P"])
            self.check_prefix(at_hit["b"], at_hit["b"] - at_hit["j"], self.prime_sum(at_hit["b"]))
            intersections.append(at_hit)
            if hit_number + 1 < out.equal:
                next_p = self.next_prime(at_hit["p"])
                current_start = self.anchor(next_p)
                current_out = self.evaluate(current_start, final_rank - current_start.i, methods)
                assert current_out.equal == out.equal - hit_number - 1
        return dict(input_first=first, input_last=last, upper_prefixes=steps + 1,
                    first=start.record(), last=end, matches=intersections,
                    closest=dict(distance=out.closest, i=out.closest_i, j=out.closest_j))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    windows = os.name == "nt"
    prime_binaries = WORK / "msys-crivo" / "ucrt64" / "bin"
    parser.add_argument("first", type=int)
    parser.add_argument("last", type=int)
    parser.add_argument("output", type=Path)
    parser.add_argument("--step", type=int, default=15_000_000_000)
    parser.add_argument("--workers", type=int, default=4)
    parser.add_argument("--methods", nargs="+", choices=["merge", "gap"], default=["merge", "gap"])
    parser.add_argument("--library", type=Path,
                        default=NATIVE / ("paired_both.dll" if windows else "paired.so"))
    parser.add_argument("--dll-dir", type=Path, default=prime_binaries if windows else None)
    parser.add_argument("--primesum", default=WORK / "primesum-1.8" / "primesum.exe" if windows else "primesum")
    parser.add_argument("--primecount", default=WORK / "primecount-9.1" / "primecount.exe" if windows else "primecount")
    parser.add_argument("--primesieve", default=prime_binaries / "primesieve.exe" if windows else "primesieve")
    parser.add_argument("--verify-anchors", action="store_true")
    parser.add_argument("--exact-lower-start", type=int)
    parser.add_argument("--resume", action="store_true",
                        help="Use completed chunks from a previously interrupted run")
    options = parser.parse_args()
    assert 10 < options.first <= options.last < 2**48 and options.step > 10**5
    counters = Counters(options.primesum, options.primecount, options.primesieve, options.dll_dir,
                        options.verify_anchors, options.library.resolve())
    options.output.mkdir(parents=True, exist_ok=True)

    def calculate(bounds):
        first, last = bounds
        output = options.output / f"{first}-{last}.json"
        anchor = options.exact_lower_start if first == options.first else None
        if options.resume and output.exists():
            report = json.loads(output.read_text(encoding="utf-8"))
            assert (report["input_first"], report["input_last"]) == bounds
            assert report["methods"] == options.methods
            assert report["anchors_cross_checked"] == options.verify_anchors
            if anchor is not None:
                assert report["first"]["b"] == anchor and report["first"]["difference"] == 0
            return report
        report = counters.range_report(first, last, options.methods, anchor)
        report["methods"] = options.methods
        report["anchors_cross_checked"] = options.verify_anchors
        output.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
        print(first, last, report["upper_prefixes"], [hit["P"] for hit in report["matches"]], flush=True)
        return report

    bounds = [(first, min(first + options.step - 1, options.last))
              for first in range(options.first, options.last + 1, options.step)]
    if len(bounds) > 1 and bounds[-1][1] - bounds[-1][0] < 200:
        bounds[-2:] = [(bounds[-2][0], bounds[-1][1])]
    with ThreadPoolExecutor(options.workers) as pool:
        reports = list(pool.map(calculate, bounds))
    for left, right in zip(reports, reports[1:]):
        assert left["input_last"] + 1 == right["input_first"]
        assert left["last"]["i"] + 1 == right["first"]["i"]
        assert left["last"]["P"] + right["first"]["p"] == right["first"]["P"]
    summary = dict(methods=options.methods, anchors_cross_checked=options.verify_anchors,
                   upper_prefixes=sum(row["upper_prefixes"] for row in reports),
                   first=reports[0]["first"], last=reports[-1]["last"],
                   matches=[hit for row in reports for hit in row["matches"]],
                   parts=[f'{row["input_first"]}-{row["input_last"]}.json' for row in reports])
    options.output.joinpath("summary.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
