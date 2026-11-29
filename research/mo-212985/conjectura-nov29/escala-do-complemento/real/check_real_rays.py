"""Cross-check genuine lower prime sums on each surviving primitive ray."""

import argparse
import ctypes as C
from fractions import Fraction as F
import json
from math import isqrt
import os
from pathlib import Path
import subprocess
import sys


HERE = Path(__file__).resolve().parent
WORK = HERE.parents[2]
sys.path.insert(0, str(HERE.parent))
from three_centers import endpoint_log, lower_log


SCALE = 10**45
MASK = (1 << 64) - 1
LMO_RECORDED_D = 2573
LMO_RECORDED_POINTS = {
    "anchor": [70_824_171_932_476, "79916922493682278926548909"],
    "end": [70_825_080_053_987, "79918939237866196303316570"],
    "closest": [70_824_171_932_477, "79916922493682278926548909"],
}
LMO_NEARBY_CONTROL = (70_824_171_929_988, 79_916_922_487_662_224_312_383_652)


class ScanResult(C.Structure):
    _fields_ = [
        (field, C.c_uint64) for field in (
            "count", "prime_count", "below", "above", "hits", "first_hit_g",
            "closest_g", "gap_hi", "gap_lo", "sum_hi", "sum_lo",
        )
    ]


def ceil_div(numerator, denominator):
    return -(-numerator // denominator)


def exponential_bounds(value):
    """Two outward rational bounds, using positive terms on [0,1]."""
    x = value / 256
    assert 0 <= x <= 1
    lower = upper = term_low = term_high = SCALE
    for n in range(1, 46):
        term_low = term_low * x.numerator // (n * x.denominator)
        term_high = ceil_div(term_high * x.numerator, n * x.denominator)
        lower += term_low
        upper += term_high
    # For x <= 1 the omitted tail is below 2/46!, which is below 1/SCALE.
    upper += 1
    for _ in range(8):
        lower = lower * lower // SCALE
        upper = ceil_div(upper * upper, SCALE)
    return F(lower, SCALE), F(upper, SCALE)


def g_interval(d, h, s):
    lower = lower_log(d, h)
    upper = endpoint_log(F(d * d, s * s))
    c = d + 2 * h
    lower_g = max(
        (2 * exponential_bounds(bounds[0])[0] + 1) / coefficient
        for bounds, coefficient in ((lower, c), (upper, s))
    )
    upper_g = min(
        (2 * exponential_bounds(bounds[1])[1] + 1) / coefficient
        for bounds, coefficient in ((lower, c), (upper, s))
    )
    first, last = lower_g.__floor__() + 1, upper_g.__ceil__() - 1
    if first % 2 == 0:
        first += 1
    if last % 2 == 0:
        last -= 1
    return lower, upper, first, last


def prime_sum(executable, cutoff, algorithm):
    output = subprocess.check_output(
        [str(executable), str(cutoff), algorithm, "--threads=2"],
        text=True, timeout=90,
    )
    return int(output.strip())


def combined(high, low):
    return (high << 64) | low


def triangle(n):
    return n * (n + 1) // 2


def verify_small_scan(native_scan):
    """Audit all signs and exact endpoint sums in slices with known small hits."""
    for d, h, first, last in ((15, 2, 1, 17), (59, 5, 1, 13), (43, 4, 3, 19)):
        c = d + 2 * h
        cutoffs = [(c * g - 1) // 2 for g in range(first, last + 1, 2)]
        actual_primes = [
            n for n in range(2, cutoffs[-1] + 1)
            if all(n % q for q in range(2, isqrt(n) + 1))
        ]
        anchored = sum(q for q in actual_primes if q < cutoffs[0])
        observed = ScanResult()
        assert native_scan(first, last, d, h, 0, anchored, C.byref(observed)) == 0
        differences = [
            sum(q for q in actual_primes if q <= B) - h * (d + h) // 2 * g**2
            for g, B in zip(range(first, last + 1, 2), cutoffs)
        ]
        assert observed.count == len(differences)
        assert observed.prime_count == sum(q >= cutoffs[0] for q in actual_primes)
        assert observed.below == sum(k < 0 for k in differences)
        assert observed.above == sum(k > 0 for k in differences)
        assert observed.hits == differences.count(0)
        assert combined(observed.sum_hi, observed.sum_lo) == sum(actual_primes)
        nearest = min(range(len(differences)), key=lambda i: abs(differences[i]))
        assert observed.closest_g == first + 2 * nearest
        assert combined(observed.gap_hi, observed.gap_lo) == abs(differences[nearest])


def verify_model(row, native_scan, executable, coverage, audit_lmo):
    d, h, s = (row[key] for key in ("d", "h", "s"))
    c = d + 2 * h
    B_log, p_log, first_g, last_g = g_interval(d, h, s)
    record = {
        "d": d, "h": h, "s": s, "primitive_complement_mass": row["mass"],
        "B_log": [str(x) for x in B_log], "p_log": [str(x) for x in p_log],
        "odd_g_interval": [first_g, last_g],
    }
    if first_g > last_g:
        record["status"] = "empty analytically"
        return record

    first_B, last_B = ((c * g - 1) // 2 for g in (first_g, last_g))
    first_p, last_p = ((s * g - 1) // 2 for g in (first_g, last_g))
    first_Y, last_Y = (triangle((d * g - 1) // 2) for g in (first_g, last_g))
    record.update({
        "B_interval": [first_B, last_B],
        "p_interval": [first_p, last_p],
        "Y_interval": [str(first_Y), str(last_Y)],
    })
    if last_p <= coverage["last_p"] and first_Y > 28:
        record["status"] = "continuous upper frontier"
        return record
    assert last_B - first_B < 10**10
    anchored = prime_sum(executable, first_B - 1, "--deleglise_rivat")
    if audit_lmo:
        assert anchored == prime_sum(executable, first_B - 1, "--lmo")
    result = ScanResult()
    assert native_scan(first_g, last_g, d, h, anchored >> 64, anchored & MASK, C.byref(result)) == 0
    assert result.count == (last_g - first_g) // 2 + 1
    assert result.count == result.below + result.above + result.hits
    assert result.hits == 0, f"Found a possible lower equality at g={result.first_hit_g}"
    last_sum = combined(result.sum_hi, result.sum_lo)
    assert last_sum == prime_sum(executable, last_B, "--deleglise_rivat")
    closest_B = (c * result.closest_g - 1) // 2
    closest_sum = prime_sum(executable, closest_B, "--deleglise_rivat")
    if audit_lmo:
        assert last_sum == prime_sum(executable, last_B, "--lmo")
        assert closest_sum == prime_sum(executable, closest_B, "--lmo")
    closest_target = h * (d + h) // 2 * result.closest_g**2
    observed_gap = abs(closest_sum - closest_target)
    assert observed_gap == combined(result.gap_hi, result.gap_lo) and observed_gap > 0
    record.update({
        "status": "excluded at every odd g by exact lower prime sums",
        "tested_odd_g": result.count,
        "terms_in_sieve": result.prime_count,
        "prime_sum_below_target": result.below, "prime_sum_above_target": result.above,
        "start_sum_DR": str(anchored),
        "last_sum_sieve_and_DR": str(last_sum),
        "closest": {
            "g": result.closest_g, "B": closest_B,
            "actual_sum_DR": str(closest_sum), "target": str(closest_target),
            "absolute_gap": str(observed_gap),
        },
    })
    return record


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--models", type=Path, default=HERE.parent / "primitive_50m.json")
    parser.add_argument("--library", type=Path, default=HERE / "scan_rays.dll")
    parser.add_argument("--dll-dir", type=Path, default=WORK / "msys-crivo" / "ucrt64" / "bin")
    parser.add_argument("--primesum", type=Path, default=WORK / "primesum-1.8" / "primesum.exe")
    parser.add_argument(
        "--audit-lmo", type=int, action="append", default=[], metavar="D",
        help="also audit the anchor, end and closest sums using LMO for direction D",
    )
    parser.add_argument("--output", type=Path, default=HERE / "real_50m.json")
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()

    if os.name == "nt":
        dll_search = os.add_dll_directory(str(args.dll_dir.resolve()))
    library = C.CDLL(str(args.library.resolve()))
    native_scan = library.scan_ray
    native_scan.argtypes = [C.c_uint64] * 6 + [C.POINTER(ScanResult)]
    native_scan.restype = C.c_int
    verify_small_scan(native_scan)
    upper = json.loads(
        (HERE.parents[1] / "cruzamentos-triangulares-primos" / "upper-frontier.json").read_text("utf-8")
    )
    coverage = {"last_p": upper["interval"][1], "last_prime_sum": str(upper["end_sum"])}
    assert upper["complete"] and not upper["hits"]

    models = json.loads(args.models.read_text("utf-8"))
    records = [
        verify_model(row, native_scan, args.primesum.resolve(), coverage, row["d"] in args.audit_lmo)
        for row in sorted(models["survivors"], key=lambda row: row["mass"])
    ]
    result = {
        "limit": models["limit"], "upper_frontier": coverage,
        "tested_odd_g": sum(row.get("tested_odd_g", 0) for row in records),
        "records": records,
    }
    # The initial run completed all three LMO checks of the least-mass direction.
    lmo_row = next((row for row in records if row["d"] == LMO_RECORDED_D and "closest" in row), None)
    if lmo_row is not None:
        reference, reference_sum = LMO_NEARBY_CONTROL
        assert prime_sum(args.primesum.resolve(), reference, "--deleglise_rivat") == reference_sum
        if LMO_RECORDED_D in args.audit_lmo:
            assert prime_sum(args.primesum.resolve(), reference, "--lmo") == reference_sum
        assert LMO_RECORDED_POINTS == {
            "anchor": [lmo_row["B_interval"][0] - 1, lmo_row["start_sum_DR"]],
            "end": [lmo_row["B_interval"][1], lmo_row["last_sum_sieve_and_DR"]],
            "closest": [lmo_row["closest"]["B"], lmo_row["closest"]["actual_sum_DR"]],
        }
        result["recorded_LMO_audit"] = {
            "d": LMO_RECORDED_D, **LMO_RECORDED_POINTS,
            "nearby_DR_and_LMO_control": [reference, str(reference_sum)],
        }
    if args.write:
        args.output.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    else:
        assert result == json.loads(args.output.read_text("utf-8"))
    print(json.dumps(result, indent=2))
    if os.name == "nt":
        dll_search.close()


if __name__ == "__main__":
    main()
