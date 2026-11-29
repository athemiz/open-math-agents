"""Construct exact brackets for smooth targets, starting from a floating-point guess."""

import argparse
from array import array
from bisect import bisect_right
import ctypes as ct
import json
from math import isqrt, log, sqrt
import os
from pathlib import Path

from smooth_indices import HERE, direct, table_cases, tri


def estimate(t):
    # The asymptotic series for li(b²) only chooses a starting argument.
    # Every decisive evaluation below is an integer equality or inequality.
    b = float(t)
    for _ in range(14):
        denominator = 2*log(b)
        term = series = 1.0
        for k in range(1, 34):
            term *= k/denominator
            series += term
        b = t/sqrt(1-2*series/denominator)
    return round(b)


class PrimeRange:
    def __init__(self, path):
        if os.name == "nt":
            self.search_path = os.add_dll_directory(str(path.resolve().parent))
        self.lib = ct.CDLL(str(path.resolve()), use_errno=True)
        self.lib.primesieve_generate_primes.argtypes = [
            ct.c_uint64, ct.c_uint64, ct.POINTER(ct.c_size_t), ct.c_int]
        self.lib.primesieve_generate_primes.restype = ct.c_void_p
        self.lib.primesieve_free.argtypes = [ct.c_void_p]
        self.lib.primesieve_free.restype = None

    def between(self, left, right):
        assert 0 <= left <= right < 2**64
        n = ct.c_size_t()
        ct.set_errno(0)
        ptr = self.lib.primesieve_generate_primes(left+1, right, ct.byref(n), 13)
        if not ptr and (n.value or ct.get_errno()):
            raise OSError(ct.get_errno(), "primesieve_generate_primes")
        result = array("Q")
        try:
            if ptr:
                result.frombytes(ct.string_at(ptr, n.value*ct.sizeof(ct.c_uint64)))
        finally:
            if ptr:
                self.lib.primesieve_free(ptr)
        return result


def certificate_factor(b):
    if b % 2 == 0 and b > 2:
        return 2
    for k in range(3, isqrt(b)+1, 2):
        if b % k == 0:
            return k
    raise ArithmeticError(("Missing compositeness witness", b))


def locate(t, primes, mass):
    anchor = estimate(t)
    initial = mass(anchor)
    y = tri(t)
    residual = y - (tri(anchor)-initial)
    shift = round(residual/(anchor*(1-1/log(anchor))))
    guess = anchor + shift
    pad = max(256, abs(shift)//16)
    while True:
        left, right = min(anchor, guess-pad), max(anchor, guess+pad)
        values = primes.between(left, right)
        # Block totals keep both storage and the cost per bisection small.
        stride = 8192
        prefix = [0]
        for i in range(0, len(values), stride):
            prefix.append(prefix[-1] + sum(values[i:i+stride]))

        def segment_sum(x):
            count = bisect_right(values, x)
            block = count//stride
            return prefix[block] + sum(values[block*stride:count])

        left_mass = initial - segment_sum(anchor)

        def nonprime_sum(x):
            return tri(x) - (left_mass + segment_sum(x))

        if nonprime_sum(left) < y <= nonprime_sum(right):
            break
        pad *= 2
    lo, hi = left+1, right
    while lo < hi:
        mid = (lo+hi)//2
        if nonprime_sum(mid) < y:
            lo = mid+1
        else:
            hi = mid
    b = lo
    assert nonprime_sum(b-1) < y < nonprime_sum(b)
    return dict(t=t, b=b, prime_sum=str(tri(b)-nonprime_sum(b)),
                compositeness_witness=certificate_factor(b))


def main(args):
    b_cases, t_cases, small = table_cases(args.table, args.catalog, args.frontier)
    primes = PrimeRange(args.library)
    args.cache.mkdir(exist_ok=True, parents=True)

    def mass(x):
        path = args.cache / f"p-{x}.txt"
        if not path.exists():
            value = direct(args.primesum, x, "--deleglise_rivat", args.threads)
            path.write_text(str(value), encoding="ascii")
        return int(path.read_bytes())

    cert = dict(within_frontier=small, smooth_cutoffs=[], smooth_targets=[])
    for key, cases in (("smooth_cutoffs", b_cases), ("smooth_targets", t_cases)):
        for n in cases:
            if n < args.minimum or n > args.maximum:
                continue
            saved = args.cache / f"{key}-{n}.json"
            if saved.exists():
                row = json.loads(saved.read_bytes())
            elif key == "smooth_cutoffs":
                s = mass(n)
                c = tri(n)-s
                floor = (isqrt(8*c+1)-1)//2
                assert tri(floor) < c < tri(floor+1)
                row = dict(b=n, prime_sum=str(s), floor_index=floor,
                           compositeness_witness=certificate_factor(n))
            else:
                row = locate(n, primes, mass)
            saved.write_text(json.dumps(row), encoding="ascii")
            cert[key].append(row)
        print(key, len(cert[key]), flush=True)
    if len(cert["smooth_cutoffs"])==len(b_cases) and len(cert["smooth_targets"])==len(t_cases):
        args.output.write_text(json.dumps(cert, indent=2)+"\n", encoding="utf-8")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("This generator requires Python assertions.")
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--table", type=Path, required=True)
    ap.add_argument("--catalog", type=Path, default=HERE.parents[1]/"cobertura_36t.json")
    ap.add_argument("--frontier", type=Path, default=HERE.parent/"fronte-47"/"certificate.json")
    ap.add_argument("--primesum", type=Path, required=True)
    ap.add_argument("--library", type=Path, required=True)
    ap.add_argument("--threads", type=int, default=4)
    ap.add_argument("--cache", type=Path, required=True)
    ap.add_argument("--minimum", type=int, default=0)
    ap.add_argument("--maximum", type=int, default=2**64)
    ap.add_argument("--output", type=Path, default=HERE/"certificate.json")
    main(ap.parse_args())
