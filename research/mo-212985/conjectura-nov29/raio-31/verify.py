import argparse
from contextlib import nullcontext
import ctypes as ct
import hashlib
import json
import os
from fractions import Fraction
from pathlib import Path
import subprocess
import time


ANCHOR = 62_133_500_000_000
LOW = 62_132_000_000_000
HIGH = 62_135_000_000_000
ANCHOR_SUM = 61_765_119_245_371_927_617_577_737


def unit_log_bounds(x):
    assert 1 <= x <= 2
    v = (x - 1) / (x + 1)
    v_squared = v * v
    n = 40
    power = v
    total = Fraction(0)
    for k in range(n):
        total += 2 * power / (2 * k + 1)
        power *= v_squared
    return total, total + 2 * power / ((2 * n + 1) * (1 - v_squared))


def log_bounds(x):
    k = x.bit_length() - 1
    left, right = unit_log_bounds(Fraction(x, 1 << k))
    two_left, two_right = unit_log_bounds(Fraction(2))
    return left + k * two_left, right + k * two_right


def check_locator(anchor_sum):
    atom = 36_200_000_000_000
    left, right = 61_000_000_000_000, 63_000_000_000_000
    c = Fraction(123, 3844)
    assert 0 < c < 1 and 2 / (c * c * atom) < Fraction(1, 10_000)
    assert log_bounds(left)[1] < 1 / c + Fraction(1, 2) - Fraction(1, 10_000)
    assert log_bounds(right)[0] > 1 / c + Fraction(13, 25)

    log_floor = Fraction(1587, 50)
    assert log_bounds(left)[0] > log_floor > 31
    assert left * (c - 1 / log_floor) > 30_000_000_000
    assert right < 8_000_000**2
    assert Fraction(195, 100) * 8_000_000 * right / 31 < 32 * 10**18
    polynomial_at_anchor = c * ANCHOR**2 / 2 + Fraction(ANCHOR, 2) + Fraction(1, 8)
    residual = anchor_sum - polynomial_at_anchor
    assert abs(residual) < 13 * 10**18
    assert 30_000_000_000 * (ANCHOR - LOW) == 45 * 10**18
    assert 30_000_000_000 * (HIGH - ANCHOR) == 45 * 10**18
    return str(residual)


class ScanResult(ct.Structure):
    _fields_ = [
        (name, ct.c_uint64)
        for name in (
            "tested", "primes", "hits", "first_hit", "positive", "final_hi", "final_lo",
            "closest_cut", "closest_hi", "closest_lo", "closest_positive",
        )
    ]


def exact(exe, x, mode):
    result = subprocess.run(
        [str(exe.resolve()), str(x), mode, "-t4"],
        capture_output=True, text=True, check=True, timeout=60,
    )
    return int(result.stdout.strip())


def limbs(n):
    return n >> 64, n % (1 << 64)


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    parser = argparse.ArgumentParser()
    parser.add_argument("--primesum", type=Path, required=True)
    parser.add_argument("--primecount", type=Path, required=True)
    parser.add_argument("--primesieve-dir", type=Path)
    parser.add_argument("--dll", type=Path, default=Path(__file__).with_name("scan.dll"))
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--audit-lmo", action="store_true")
    args = parser.parse_args()

    started = time.perf_counter()
    endpoints = [LOW, ANCHOR, HIGH]
    sums = {x: exact(args.primesum, x, "-d") for x in endpoints}
    assert sums[ANCHOR] == ANCHOR_SUM
    assert exact(args.primesum, ANCHOR, "-l") == sums[ANCHOR]
    if args.audit_lmo:
        assert all(exact(args.primesum, x, "-l") == sums[x] for x in (LOW, HIGH))
    residual = check_locator(sums[ANCHOR])
    ranks = {x: exact(args.primecount, x, "-g") for x in endpoints}

    dll_search = (os.add_dll_directory(str(args.primesieve_dir.resolve()))
                  if os.name == "nt" and args.primesieve_dir else nullcontext())
    with dll_search:
        scan = ct.CDLL(str(args.dll.resolve())).scan_ray31
        scan.argtypes = [ct.c_uint64] * 4 + [ct.POINTER(ScanResult)]
        scan.restype = ct.c_int
        segments = []
        assert ANCHOR % 62 != 31
        for lo, hi in zip(endpoints, endpoints[1:]):
            result = ScanResult()
            status = scan(lo, hi, *limbs(sums[lo]), ct.byref(result))
            if status:
                raise RuntimeError(f"native scanner returned {status}")
            assert result.tested == (hi - 31) // 62 - (lo - 1 - 31) // 62
            assert result.primes == ranks[hi] - ranks[lo]
            assert (result.final_hi << 64 | result.final_lo) == sums[hi]
            distance = result.closest_hi << 64 | result.closest_lo
            closest = distance if result.closest_positive else -distance
            segments.append({
                "start_inclusive": lo,
                "end_inclusive": hi,
                "tested": result.tested,
                "primes_in_start_exclusive_end_inclusive": result.primes,
                "matches": result.hits,
                "first_match": result.first_hit if result.hits else None,
                "positive": result.positive,
                "closest_cut": result.closest_cut,
                "closest_signed_residual_times_eight": closest,
            })

    for segment in segments:
        x = segment["closest_cut"]
        assert x % 62 == 31
        g = x // 31
        direct = 8 * exact(args.primesum, x, "-d") - 123 * g * g - 124 * g - 1
        assert direct == segment["closest_signed_residual_times_eight"]

    report = {
        "bracket": [LOW, HIGH],
        "anchor": ANCHOR,
        "anchor_residual": residual,
        "sums_and_counts": {str(x): {"sum": sums[x], "count": ranks[x]} for x in endpoints},
        "segments": segments,
        "total_tested": sum(segment["tested"] for segment in segments),
        "total_matches": sum(segment["matches"] for segment in segments),
        "native_source_sha256": hashlib.sha256(Path(__file__).with_name("scan.c").read_bytes()).hexdigest(),
        "lmo_checked": endpoints if args.audit_lmo else [ANCHOR],
        "seconds": round(time.perf_counter() - started, 3),
    }
    payload = json.dumps(report, indent=2)
    args.out.write_text(payload + "\n", encoding="utf-8")
    print(payload)


if __name__ == "__main__":
    main()
