"""Independently accumulate actual primes across the two ranges of near rows."""

import argparse
import ctypes
import hashlib
import json
import os
import subprocess
import time
from concurrent.futures import ThreadPoolExecutor, as_completed
from contextlib import ExitStack
from pathlib import Path


HERE = Path(__file__).resolve().parent
WORK = HERE.parents[1]
UINT64 = ctypes.c_uint64


class Snapshot(ctypes.Structure):
    _fields_ = [(name, UINT64) for name in ("count", "high", "low")]


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def triangular(index):
    return index * (index + 1) // 2


def primesum(executable, cut):
    command = [str(executable), str(cut), "--deleglise_rivat", "-t1"]
    return int(subprocess.check_output(command, text=True))


def scan_part(kernel, lo, hi, queries):
    cuts = sorted({x for x in queries if lo < x < hi} | {hi})
    results = (Snapshot * len(cuts))()
    started = time.monotonic()
    status = kernel(lo, (UINT64 * len(cuts))(*cuts), len(cuts), results)
    require(status == 0, f"Native iterator returned {status} for ({lo}, {hi}]")
    local = {x: (record.count, (record.high << 64) | record.low)
             for x, record in zip(cuts, results, strict=True)}
    return local, time.monotonic() - started


def sample_input():
    return dict(start_exclusive=7, end_inclusive=12, radius=2, primes_in_interval=1,
                nonprime_sum_at_end="50", hits=[
        dict(b=9, t=7, tri_minus_nonprime=0, p_anchor=8, sum_anchor="17",
             upper_prime=11, below=11, above=0),
        dict(b=10, t=8, tri_minus_nonprime=-2, p_anchor=12, sum_anchor="28",
             upper_prime=13, below=8, above=5),
    ])


def verify(data, kernel, oracle, workers, sample):
    lower_cuts = [data["start_exclusive"], data["end_inclusive"]]
    upper_cuts = ([6, 10, 14, 18] if sample else
                  [202_780_000_000_000 + i * 220_000_000_000 for i in range(6)])

    rows = data["hits"]
    require(len(rows) == (2 if sample else 22), "Unexpected number of rows")
    require(len({row["b"] for row in rows}) == len(rows), "Duplicate lower endpoints")
    lower_queries, upper_queries = set(), set()
    for row in rows:
        b, p = row["b"], row["upper_prime"]
        require(lower_cuts[0] < b <= lower_cuts[-1], f"Lower cut {b} is outside the audit")
        require(upper_cuts[0] <= row["p_anchor"] < p <= upper_cuts[-1] and p - 1 >= upper_cuts[0],
                f"The upper row for {p} is outside the audit")
        lower_queries.update((b - 1, b))
        upper_queries.update((row["p_anchor"], p - 1, p))

    parts = [(name, lo, hi, queries)
             for name, cuts, queries in (("lower", lower_cuts, lower_queries),
                                         ("upper", upper_cuts, upper_queries))
             for lo, hi in zip(cuts, cuts[1:])]
    all_cuts = sorted(set(lower_cuts + upper_cuts))
    masses = {"lower": {}, "upper": {}}
    intervals = []
    with ThreadPoolExecutor(workers) as scan_pool, ThreadPoolExecutor(4) as oracle_pool:
        scans = {scan_pool.submit(scan_part, kernel, lo, hi, queries): (name, lo, hi)
                 for name, lo, hi, queries in parts}
        anchors = dict(zip(all_cuts, oracle_pool.map(lambda n: primesum(oracle, n), all_cuts),
                           strict=True))
        for task in as_completed(scans):
            name, lo, hi = scans[task]
            local, seconds = task.result()
            count, mass = local[hi]
            require(anchors[lo] + mass == anchors[hi], f"Exact endpoint mass mismatch at {hi}")
            masses[name][lo] = anchors[lo]
            masses[name].update((n, anchors[lo] + difference) for n, (_, difference) in local.items())
            intervals.append(dict(range=name, lo=lo, hi=hi, prime_count=count,
                                  start_prime_sum=str(anchors[lo]), end_prime_sum=str(anchors[hi]),
                                  interval_prime_sum=str(mass), seconds=round(seconds, 3)))
            print(f"{name} ({lo}, {hi}]  {count:>12,} primes  {seconds:>6.1f}s", flush=True)

    lo, hi = lower_cuts
    require(sum(part["prime_count"] for part in intervals if part["range"] == "lower")
            == data["primes_in_interval"], "Lower prime count disagrees with the archive")
    nonprime_at_end = triangular(hi) - masses["lower"][hi]
    require(nonprime_at_end == int(data["nonprime_sum_at_end"]),
            "Lower ending nonprime mass disagrees with the archive")

    audited = []
    for row in rows:
        b, t, p = row["b"], row["t"], row["upper_prime"]
        lower, upper = masses["lower"], masses["upper"]
        p_b_minus_1, p_b = lower[b - 1], lower[b]
        p_p_minus_1, p_p = upper[p - 1], upper[p]
        anchor = upper[row["p_anchor"]]
        target = triangular(t)
        nonprime = triangular(b) - p_b
        gap, below, above = target - nonprime, target - p_p_minus_1, p_p - target
        require(p_b_minus_1 == p_b, f"Lower endpoint {b} is prime")
        require(gap == row["tri_minus_nonprime"] and abs(gap) <= data["radius"],
                f"Lower signed difference disagrees at {b}")
        require(p_p - p_p_minus_1 == p and below > 0 and above >= 0,
                f"Upper endpoint {p} fails to bracket the triangular target")
        require((below, above) == (row["below"], row["above"]),
                f"Upper signed differences disagree at {p}")
        require(anchor == int(row["sum_anchor"]), f"Archived intermediate anchor fails at {p}")
        audited.append(dict(b=b, t=t, p=p, triangular=str(target), nonprime_sum=str(nonprime),
                            prime_sum_b_minus_1=str(p_b_minus_1), prime_sum_b=str(p_b),
                            prime_sum_p_minus_1=str(p_p_minus_1), prime_sum_p=str(p_p),
                            p_anchor=row["p_anchor"], sum_anchor=str(anchor),
                            tri_minus_nonprime=gap, below=below, above=above))

    return dict(rows_checked=len(audited), lower_coverage=[lo, hi], upper_coverage=upper_cuts,
                prime_sum_algorithm="primesum --deleglise_rivat -t1",
                enumerated_primes=sum(part["prime_count"] for part in intervals),
                lower_nonprime_sum_at_end=str(nonprime_at_end),
                intervals=sorted(intervals, key=lambda part: part["lo"]), rows=audited)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path, default=HERE.parent / "cobertura/gaps.json")
    parser.add_argument("--library", type=Path,
                        default=HERE / ("scan.dll" if os.name == "nt" else "scan.so"))
    parser.add_argument("--primesieve-bin", type=Path, default=WORK / "msys-crivo/ucrt64/bin")
    parser.add_argument("--primesum", type=Path, default=WORK / "primesum-1.8/primesum.exe")
    parser.add_argument("--workers", type=int, default=6)
    parser.add_argument("--sample", action="store_true")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if args.workers < 1:
        parser.error("--workers must be positive")
    source = None if args.sample else args.input.read_bytes()
    data = sample_input() if args.sample else json.loads(source)
    with ExitStack() as stack:
        if os.name == "nt":
            stack.enter_context(os.add_dll_directory(str(args.primesieve_bin.resolve())))
        library = ctypes.CDLL(str(args.library.resolve()))
        kernel = library.scan_prime_prefixes
        kernel.argtypes = (UINT64, ctypes.POINTER(UINT64), ctypes.c_size_t, ctypes.POINTER(Snapshot))
        kernel.restype = ctypes.c_int
        result = verify(data, kernel, args.primesum.resolve(), args.workers, args.sample)
    if source is not None:
        result["input_sha256"] = hashlib.sha256(source).hexdigest()
    if args.output:
        args.output.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(f'Verified {result["rows_checked"]} rows and enumerated {result["enumerated_primes"]:,} primes.')


if __name__ == "__main__":
    main()
