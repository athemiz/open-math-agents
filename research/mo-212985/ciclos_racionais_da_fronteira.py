"""Enumerate integral levels of the continuous inverse-index difference.

The starting nonprime sum, prime count and endpoint must be independently
known. A level is considered if its height is strictly above the starting
value and at most the ending value. All crossing comparisons are integral.
"""
import argparse
import ctypes as ct
import json
from math import gcd, isqrt
import os
from pathlib import Path


def triangle(n):
    return n * (n + 1) // 2


def next_gap_index(b, u):
    root = (isqrt(8 * (triangle(b) - u) + 1) - 1) // 2
    return b - root - 1


def segmented_primes(start, stop, library):
    handle = ct.CDLL(str(library.resolve()))
    fetch = handle.primesieve_generate_primes
    fetch.argtypes = [ct.c_uint64, ct.c_uint64, ct.POINTER(ct.c_size_t), ct.c_int]
    fetch.restype = ct.POINTER(ct.c_uint64)
    release = handle.primesieve_free
    release.argtypes = [ct.c_void_p]
    for lo in range(start, stop+1, 10_000_000):
        length = ct.c_size_t()
        # UINT64_PRIMES follows INT64_PRIMES in the public C enumeration.
        data = fetch(lo, min(lo+9_999_999, stop), ct.byref(length), 13)
        if not data and length.value:
            raise RuntimeError("libprimesieve failed to return an integer array")
        try:
            for i in range(length.value):
                yield data[i]
        finally:
            release(data)


def scan(start, stop, u, k, primes, store_limit=32):
    if not (4 <= start < stop and start % 2 == stop % 2 == 0 and u > 0):
        raise ValueError("expected an even start and end, with positive starting prime sum")
    start_u, start_k = u, k
    h = next_gap_index(start, u)
    first_cycle = k-h
    left = start
    cycles = 0
    best = None
    best_count = 0
    best_example = None
    low_denominators = []

    def consume(right):
        nonlocal h, cycles, best, best_count, best_example
        while h > 0 and h*(2*right+1-h) >= 2*u:
            # The real lower endpoint is U/h + (h-1)/2.
            numerator = 2*u + h*(h-1)
            denominator = 2*h
            assert denominator*left < numerator <= denominator*right
            assert first_cycle+cycles == k-h
            common = gcd(numerator, denominator)
            den = denominator//common
            sets_record = best is None or den < best
            if sets_record:
                best, best_count = den, 1
            elif den == best:
                best_count += 1
            if sets_record or den <= store_limit:
                b_num = numerator//common
                t_num = b_num-h*den
                divisor = 1 if den % 2 == 0 else 2
                y_num = t_num*(t_num+den)//divisor
                y_den = 2*den**2//divisor
                assert gcd(y_num, y_den) == 1
                row = dict(cycle=k-h, h=h, b_num=b_num, b_den=den,
                           y_num=str(y_num), y_den=y_den)
                if sets_record:
                    best_example = row
                if den <= store_limit:
                    low_denominators.append(row)
            h -= 1
            cycles += 1

    for prime in primes:
        assert left < prime <= stop
        consume(prime-1)
        left = prime
        u += prime
        k += 1
        h += 1
    consume(stop)
    assert h == next_gap_index(stop, u)
    assert first_cycle+cycles == k-h
    return dict(start_exclusive=start, end_inclusive=stop, start_sum=str(start_u),
                start_count=start_k, end_sum=str(u), end_count=k,
                end_nonprime_sum=str(triangle(stop)-u), first_cycle=first_cycle,
                cycles=cycles, min_index_denominator=best, min_count=best_count,
                min_example=best_example,
                retained_through=store_limit, small_denominators=low_denominators)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--anchor", type=Path, required=True)
    ap.add_argument("--end", type=int, required=True)
    ap.add_argument("--library", type=Path, required=True)
    ap.add_argument("--output", type=Path, required=True)
    args = ap.parse_args()
    anchor = json.loads(args.anchor.read_bytes())
    start = anchor["end_inclusive"]
    u = int(anchor["prime_sum_at_end"])
    k = anchor["prime_count_at_end"]
    assert str(triangle(start)-u) == anchor["nonprime_sum_at_end"]
    if os.name == "nt":
        dll_dir = os.add_dll_directory(str(args.library.resolve().parent))
    report = scan(start, args.end, u, k, segmented_primes(start+1, args.end, args.library))
    args.output.write_text(json.dumps(report, indent=2)+"\n", encoding="utf8")
    print(json.dumps(report))
