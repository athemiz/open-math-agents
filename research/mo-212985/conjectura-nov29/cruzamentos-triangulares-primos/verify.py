#!/usr/bin/env python3
"""Reproduce the continued-fraction and direct scans on prime prefix sums."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import ctypes
import json
from math import isqrt
import os
from pathlib import Path
import subprocess
from time import perf_counter


HERE = Path(__file__).resolve().parent
WORK = HERE.parents[1]
PRIME_BIN = WORK / "msys-crivo" / "ucrt64" / "bin"
FRONTIER = HERE.parent / "fronte-47" / "certificate.json"
WORD_MASK = (1 << 64) - 1


class Hit(ctypes.Structure):
    _fields_ = [(name, ctypes.c_uint64) for name in ("prime", "rank", "t")]


class Result(ctypes.Structure):
    _fields_ = [
        (name, ctypes.c_uint64)
        for name in (
            "first", "last", "primes", "sum_high", "sum_low", "t", "slack",
            "blocks", "candidates", "fallbacks", "hit_count",
        )
    ]


def triangle(t):
    return t * (t + 1) // 2


def ceiling(n):
    t = (isqrt(8 * n + 1) - 1) // 2
    if triangle(t) < n:
        t += 1
    return t


def tool_value(executable, n, algorithm):
    return int(subprocess.check_output([str(executable), str(n), algorithm, "-t1"], text=True))


def anchor(args, n, two_methods=False):
    mass = tool_value(args.primesum, n, "-d")
    rank = tool_value(args.primecount, n, "--gourdon")
    if two_methods:
        assert mass == tool_value(args.primesum, n, "-l"), n
        assert rank == tool_value(args.primecount, n, "--deleglise-rivat"), n
    return mass, rank


def previous_endpoint(certificate):
    """Accept either the lower frontier's prime bracket or a complete upper scan."""
    if "prime_prefix_bracket" in certificate:
        bracket = certificate["prime_prefix_bracket"]
        first = bracket["terminal_prime"]
        mass = int(bracket["preceding_sum"])
        assert mass + first - 1 == int(certificate["inclusive_value_bound"])
        return first - 1, mass, bracket["direct_prime_counts"]["--gourdon"][0], first
    assert certificate["complete"] is True
    last_segment = certificate["certified_segments"][-1]
    assert last_segment["interval"][1] == certificate["interval"][1]
    out = last_segment["filtered"]
    assert out["sum"] == certificate["end_sum"] == triangle(out["t"]) - out["slack"]
    assert last_segment["start_rank"] + out["primes"] == certificate["end_rank"]
    return certificate["interval"][1], certificate["end_sum"], certificate["end_rank"], None


def scan(native, lo, hi, start_sum, rank, use_filter):
    storage = (Hit * 128)()
    result = Result()
    t = ceiling(start_sum)
    code = native(
        lo, hi, rank, start_sum >> 64, start_sum & WORD_MASK, t,
        triangle(t) - start_sum, use_filter, storage, len(storage), ctypes.byref(result),
    )
    if code:
        raise RuntimeError(f"native scanner error {code} on ({lo}, {hi}]")
    reported = {name: getattr(result, name) for name, _ in Result._fields_}
    reported["sum"] = reported.pop("sum_high") << 64 | reported.pop("sum_low")
    reported["hits"] = [dict(prime=h.prime, rank=h.rank, t=h.t) for h in storage[:result.hit_count]]
    reported["hits"].sort(key=lambda h: h["rank"])
    assert len({h["rank"] for h in reported["hits"]}) == result.hit_count
    return reported


def run_both(native, lo, hi, start_sum, start_rank):
    start = perf_counter()
    filtered = scan(native, lo, hi, start_sum, start_rank, True)
    filtered_secs = perf_counter() - start
    start = perf_counter()
    direct = scan(native, lo, hi, start_sum, start_rank, False)
    direct_secs = perf_counter() - start
    for key in direct.keys() - {"blocks", "candidates", "fallbacks"}:
        assert direct[key] == filtered[key], (lo, hi, key, direct[key], filtered[key])
    return dict(
        interval=[lo, hi],
        start_sum=start_sum,
        start_rank=start_rank,
        filtered=filtered,
        filtered_seconds=round(filtered_secs, 4),
        direct_seconds=round(direct_secs, 4),
    )


def controls(args, native):
    # Direct prime sieve and square test permit a check including tiny anchors.
    stop = 1_300_000
    sieve = bytearray(b"\x01") * (stop + 1)
    sieve[:2] = b"\x00\x00"
    for p in range(2, isqrt(stop) + 1):
        if sieve[p]:
            sieve[p * p::p] = b"\x00" * ((stop - p * p) // p + 1)
    mass = rank = 0
    expected = []
    for p, prime in enumerate(sieve):
        if prime:
            rank += 1
            mass += p
            root = isqrt(8 * mass + 1)
            if root * root == 8 * mass + 1:
                expected.append(dict(prime=p, rank=rank, t=(root - 1) // 2))
    small = run_both(native, 0, stop, 0, 0)
    assert small["filtered"]["hits"] == expected
    assert (small["filtered"]["sum"], small["filtered"]["primes"]) == (mass, rank)
    distant_prime = 8_895_645_933_511
    lo, hi = distant_prime - 20_000_000, distant_prime + 35_000_000
    start_sum, start_rank = anchor(args, lo, two_methods=True)
    distant = run_both(native, lo, hi, start_sum, start_rank)
    assert distant["filtered"]["hits"] == [
        dict(prime=distant_prime, rank=309_101_198_255, t=1_643_184_242_208)
    ]
    assert distant["filtered"]["candidates"] > 0
    end_sum, end_rank = anchor(args, hi, two_methods=True)
    assert (distant["filtered"]["sum"], start_rank + distant["filtered"]["primes"]) == (end_sum, end_rank)
    return [small, distant]


def save(path, data):
    temp = path.with_suffix(".tmp")
    temp.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
    temp.replace(path)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--library", type=Path, default=HERE / "scan.dll")
    parser.add_argument("--dll-dir", type=Path, default=PRIME_BIN)
    parser.add_argument("--primesum", type=Path, default=WORK / "primesum-1.8" / "primesum.exe")
    parser.add_argument("--primecount", type=Path, default=WORK / "primecount-9.1" / "primecount.exe")
    parser.add_argument("--controls", action="store_true")
    parser.add_argument("--previous", type=Path, default=FRONTIER)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--end", type=int)
    parser.add_argument("--step", type=int, default=50_000_000_000)
    parser.add_argument("--workers", type=int, default=4)
    args = parser.parse_args()
    if hasattr(os, "add_dll_directory"):
        dll_directory = os.add_dll_directory(str(args.dll_dir.resolve()))
    native = ctypes.CDLL(str(args.library.resolve())).upper_scan
    native.restype = ctypes.c_int
    native.argtypes = [ctypes.c_uint64] * 7 + [
        ctypes.c_int, ctypes.POINTER(Hit), ctypes.c_uint64, ctypes.POINTER(Result)
    ]
    if args.controls:
        checked = controls(args, native)
        if args.output:
            save(args.output, checked)
        print(json.dumps(checked, indent=2))
        return

    preceding = json.loads(args.previous.read_text(encoding="utf-8-sig"))
    lo, mass, rank, expected_first = previous_endpoint(preceding)
    if not args.end or args.end <= lo or args.step <= 0 or args.workers <= 0:
        parser.error("pass an end index above the previous frontier and positive step and workers")
    intervals = [(x, min(x + args.step, args.end)) for x in range(lo, args.end, args.step)]
    prior_anchor = mass, rank

    def run(interval):
        left, right = interval
        start_sum, start_rank = prior_anchor if left == lo else anchor(args, left)
        checked = run_both(native, left, right, start_sum, start_rank)
        print(json.dumps(checked), flush=True)
        return checked

    with ThreadPoolExecutor(max_workers=args.workers) as pool:
        futures = {interval: pool.submit(run, interval) for interval in intervals}
        with ThreadPoolExecutor(max_workers=1) as endpoint_pool:
            endpoint = endpoint_pool.submit(anchor, args, args.end, two_methods=True)
            joined = []
            mass, rank = prior_anchor
            for interval, future in futures.items():
                segment = future.result()
                out = segment["filtered"]
                assert (segment["start_sum"], segment["start_rank"]) == (mass, rank), interval
                mass = out["sum"]
                rank += out["primes"]
                joined.append(segment)
                if args.output:
                    save(args.output, dict(complete=False, certified_segments=joined))
            high_sum, high_rank = endpoint.result()
    assert (mass, rank) == (high_sum, high_rank)
    if expected_first is not None:
        assert joined[0]["filtered"]["first"] == expected_first
    combined = dict(
        complete=True,
        interval=[lo, args.end],
        start_sum=prior_anchor[0],
        start_rank=prior_anchor[1],
        end_sum=high_sum,
        end_rank=high_rank,
        prime_prefixes=rank - prior_anchor[1],
        filtered_candidates=sum(s["filtered"]["candidates"] for s in joined),
        fallback_prefixes=sum(s["filtered"]["fallbacks"] for s in joined),
        hits=[h for s in joined for h in s["filtered"]["hits"]],
        certified_segments=joined,
    )
    if args.output:
        save(args.output, combined)
    print(json.dumps({k: v for k, v in combined.items() if k != "certified_segments"}), flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("This verifier requires Python assertions.")
    main()
