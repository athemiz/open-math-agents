"""Verify rational locators and scan the resulting k=1 windows by two exact methods."""

from argparse import ArgumentParser
from contextlib import ExitStack
import ctypes as ct
import hashlib
import json
from math import isqrt
import os
from pathlib import Path
from subprocess import run
from time import perf_counter

from locate import RAYS, locate, verify_previous


U64 = ct.c_uint64
Hit = ct.CFUNCTYPE(None, U64, U64)
NearHit = ct.CFUNCTYPE(None, U64, U64, ct.c_int64)
HERE = Path(__file__).resolve().parent
NATIVE_MAX_STOP = 8_000_000_000_000_000


class RayResult(ct.Structure):
    _fields_ = [(field, U64) for field in (
        "tested", "primes", "positive", "matches", "final_hi", "final_lo",
        "closest_cut", "closest_hi", "closest_lo", "closest_positive",
    )]


class GapState(ct.Structure):
    _fields_ = [(field, U64) for field in ("index", "residual", "primes")]


def tri(n):
    return n * (n + 1) // 2


def scaled_ray_residual(m, b, mass):
    return m * m * (8 * mass - 4 * b - 1) - (4 * m - 1) * b * b


def gap_state(b, prime_sum):
    value = tri(b) - prime_sum
    n = (isqrt(8 * value + 1) - 1) // 2
    n += tri(n) < value
    return GapState(n, tri(n) - value, 0)


def direct(executable, x, mode, threads, timeout):
    started = perf_counter()
    result = run([str(executable), str(x), mode, f"-t{threads}"],
                 encoding="utf8", capture_output=True, check=True, timeout=timeout)
    return int(result.stdout.strip()), round(perf_counter() - started, 6)


def load_libraries(dirs, ray_library, gap_library):
    with ExitStack() as stack:
        if os.name == "nt":
            for directory in dirs:
                stack.enter_context(os.add_dll_directory(str(directory.resolve())))
        ray = ct.CDLL(str(ray_library.resolve())).scan_ray
        gaps = ct.CDLL(str(gap_library.resolve())).scan_near
    ray.argtypes = [U64] * 5 + [ct.POINTER(RayResult), Hit]
    ray.restype = ct.c_int
    gaps.argtypes = [U64, U64, U64, ct.POINTER(GapState), NearHit]
    gaps.restype = ct.c_int
    return ray, gaps


def scan(ray, gaps, m, lo, hi, sum_lo, sum_hi, count):
    ray_hits = []
    all_hits = []

    @Hit
    def ray_hit(endpoint, index):
        ray_hits.append((endpoint, index))

    @NearHit
    def gap_hit(endpoint, index, residual):
        all_hits.append((endpoint, index, residual))

    ray_result = RayResult()
    started = perf_counter()
    rc = ray(m, lo, hi, sum_lo >> 64, sum_lo % (1 << 64), ct.byref(ray_result), ray_hit)
    ray_seconds = round(perf_counter() - started, 6)
    if rc != 0:
        raise RuntimeError(f"Ray scanner returned {rc}.")
    assert ray_result.tested == (hi - m) // (2 * m) - (lo - m) // (2 * m)
    assert (ray_result.final_hi << 64) + ray_result.final_lo == sum_hi
    assert ray_result.primes == count
    assert ray_result.matches == len(ray_hits)

    initial, final = gap_state(lo, sum_lo), gap_state(hi, sum_hi)
    started = perf_counter()
    rc = gaps(lo, hi, 0, ct.byref(initial), gap_hit)
    gap_seconds = round(perf_counter() - started, 6)
    if rc != 0:
        raise RuntimeError(f"Gap scanner returned {rc}.")
    assert initial.index == final.index and initial.residual == final.residual
    assert initial.primes == count
    assert all(residual == 0 for _, _, residual in all_hits)
    assert len({b for b, _, _ in all_hits}) == len(all_hits)
    assert all(lo < endpoint <= hi for endpoint, _, _ in all_hits)
    assert ray_hits == [(b, t) for b, t, _ in all_hits if b == m * (2 * b - 2 * t - 1)]
    closest = (ray_result.closest_hi << 64) + ray_result.closest_lo
    return {"ray_candidates": ray_result.tested, "ray_matches": ray_hits,
            "all_lower_matches": [(b, t) for b, t, _ in all_hits],
            "ray_positive_residuals": ray_result.positive,
            "closest_ray_cutoff": ray_result.closest_cut,
            "closest_signed_residual_times_eight": str(closest if ray_result.closest_positive else -closest),
            "ray_seconds": ray_seconds, "gap_seconds": gap_seconds}


def audit_one(ray, gaps, bounds, options):
    m = bounds["m"]
    lo, hi = bounds["tight"]
    anchors = []
    for b in (lo, hi):
        mass, mass_seconds = direct(options.primesum, b, "--deleglise_rivat", options.threads, options.timeout)
        count, count_seconds = direct(options.primecount, b, "--gourdon", options.threads, options.timeout)
        anchors.append({"cutoff": b, "prime_sum": str(mass), "prime_count": count,
                        "prime_sum_seconds": mass_seconds, "prime_count_seconds": count_seconds})
    left, right = anchors
    sum_lo, sum_hi = int(left["prime_sum"]), int(right["prime_sum"])
    endpoint_residuals = [scaled_ray_residual(m, lo, sum_lo), scaled_ray_residual(m, hi, sum_hi)]
    assert endpoint_residuals[0] > 0 > endpoint_residuals[1]
    count = right["prime_count"] - left["prime_count"]
    results = scan(ray, gaps, m, lo, hi, sum_lo, sum_hi, count)

    # The boundary itself is excluded analytically on the ray. Record if the
    # square test would see a lower equality there, including a possible plateau.
    initial = gap_state(lo, sum_lo)
    results["left_boundary_triangular_index"] = initial.index if initial.residual == 0 else None
    for b, t in results["all_lower_matches"]:
        exact_mass, _ = direct(options.primesum, b, "--deleglise_rivat", options.threads, options.timeout)
        assert tri(b) - exact_mass == tri(t)
    closest = results["closest_ray_cutoff"]
    assert lo < closest <= hi and closest % (2 * m) == m
    closest_sum, elapsed = direct(options.primesum, closest, "--deleglise_rivat", options.threads, options.timeout)
    g = closest // m
    exact_residual = 8 * closest_sum - ((4 * m - 1) * g * g + 4 * closest + 1)
    assert exact_residual == int(results["closest_signed_residual_times_eight"])
    return {**bounds, "anchors": anchors, "endpoint_scaled_residuals": [str(x) for x in endpoint_residuals],
            "primes": count, "nonprimes": hi - lo - count,
            **results, "direct_closest_check_seconds": elapsed}


def main():
    if not __debug__:
        raise RuntimeError("Run without -O.")
    parser = ArgumentParser(description=__doc__)
    for name in ("research-root", "primesum", "primecount", "ray-library", "gap-library", "output"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--dll-dir", type=Path, action="append", default=[])
    parser.add_argument("--rays", nargs="+", type=int, choices=RAYS, default=RAYS[:3])
    parser.add_argument("--threads", type=int, default=4)
    parser.add_argument("--timeout", type=int, default=180)
    parser.add_argument("--max-positions", type=int, default=12_000_000_000)
    args = parser.parse_args()
    args.primecount, args.primesum = args.primecount.resolve(), args.primesum.resolve()
    if min(args.threads, args.timeout, args.max_positions) < 1:
        parser.error("Resource limits must be positive.")
    verify_previous(args.research_root, args.rays)
    brackets = [locate(m) for m in args.rays]
    if any(bracket["span"] > args.max_positions for bracket in brackets):
        parser.error("A ray window exceeds --max-positions.")
    if any(bracket["tight"][1] > NATIVE_MAX_STOP for bracket in brackets):
        parser.error("A ray window exceeds the native scanner's cutoff limit.")
    ray, gaps = load_libraries(args.dll_dir, args.ray_library, args.gap_library)
    control = scan(ray, gaps, 3, 7, 13, 17, 41, 2)
    assert control["all_lower_matches"] == control["ray_matches"] == [(9, 7)]
    output = {"source_sha256": hashlib.sha256((HERE / "scan_ray.c").read_bytes()).hexdigest(),
              "ray_library_sha256": hashlib.sha256(args.ray_library.read_bytes()).hexdigest(),
              "gap_library_sha256": hashlib.sha256(args.gap_library.read_bytes()).hexdigest(),
              "anchor_threads": args.threads, "max_positions_per_ray": args.max_positions,
              "native_max_stop": NATIVE_MAX_STOP,
              "direct_timeout_seconds": args.timeout, "rays": []}
    for bounds in brackets:
        print(f"Checking m={bounds['m']}, {bounds['span']:,} positions", flush=True)
        start = perf_counter()
        result = audit_one(ray, gaps, bounds, args)
        result["total_seconds"] = round(perf_counter() - start, 6)
        output["rays"].append(result)
        args.output.write_text(json.dumps(output, indent=2) + "\n", encoding="utf8")
        print(json.dumps(result, indent=2), flush=True)


if __name__ == "__main__":
    main()
