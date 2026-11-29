"""Certify the crossing of (sqrt(8*y+1)-2*j(y))/i(y) with 3/16."""

import argparse
from bisect import bisect_left, bisect_right
from contextlib import ExitStack
import ctypes as ct
from decimal import Decimal as D, getcontext
from itertools import accumulate
import json
from math import isqrt, log, sqrt
import os
from pathlib import Path
import subprocess


def evaluate(executable, cutoff, *settings):
    return int(subprocess.check_output([str(executable.resolve()), str(cutoff), *settings,
                                        "-t4"], timeout=240))


def prime_state(x, args):
    return (evaluate(args.primecount, x, "--gourdon"),
            evaluate(args.primesum, x, "--deleglise_rivat"))


class LocalPrimes:
    """Translate an exact prime count and sum at the anchor to nearby cuts."""

    def __init__(self, lib, x, state, radius):
        self.lo, self.hi = x-radius, x+radius
        size = ct.c_size_t()
        ptr = lib.primesieve_generate_primes(self.lo, self.hi, ct.byref(size), 13)
        try:
            self.primes = [ptr[k] for k in range(size.value)]
        finally:
            lib.primesieve_free(ptr)
        self.sums = list(accumulate(self.primes, initial=0))
        index = bisect_right(self.primes, x)
        self.initial_count = state[0]-index
        self.initial_sum = state[1]-self.sums[index]

    def state(self, b):
        if not self.lo <= b <= self.hi:
            raise ValueError("Cutoff outside the segmented interval")
        i = bisect_right(self.primes, b)
        return self.initial_count+i, self.initial_sum+self.sums[i]

    def inverse_sum(self, y):
        k = bisect_left(self.sums, y-self.initial_sum)
        if not 1 <= k <= len(self.primes):
            raise ValueError("The segmented prime interval does not straddle the mass")
        return self.primes[k-1], self.initial_count+k, self.initial_sum+self.sums[k]


def upper_cut(y, b, args, lib):
    x = round(b*sqrt(log(b)+1))
    for _ in range(10):
        state = prime_state(x, args)
        step = round((y-state[1])*log(x)/x)
        if abs(step) <= 300_000:
            local = LocalPrimes(lib, x, state, 2000+2*abs(step))
            return local.inverse_sum(y)
        x += step
    raise ArithmeticError("Prime-mass locator did not converge")


def row(b, lower, upper):
    pi_b, p_b = lower
    q, pi_q, p_q = upper
    j = b-pi_b
    y = b*(b+1)//2 - p_b
    iq = q*pi_q-(p_q-y)
    rhs = 32*j*q+3*iq
    if min(iq, rhs) <= 0 or not 0 <= p_q-y < q:
        raise ArithmeticError("Incorrect active upper prime")
    return dict(B=b, pi_B=pi_b, P_B=p_b, j=j, y=y, q=q, pi_q=pi_q, P_q=p_q,
                i_times_q=iq, sign_witness=(16*q)**2*(8*y+1)-rhs**2)


def locate(args, lib):
    b = 94_000_000_000_000
    for _ in range(14):
        lower = prime_state(b, args)
        y = b*(b+1)//2-lower[1]
        upper = upper_cut(y, b, args, lib)
        data = row(b, lower, upper)
        q = D(data["q"])
        i, j = D(data["i_times_q"])/q, D(data["j"])
        a = D(8*y+1).sqrt()
        f, g = 4*q*i/a-a, q*i/b-j
        step = int(-(a-2*j-3*i/16)*q*i/((f-2*g)*b*(1-1/D(b).ln())))
        print(f"B={b}, projected step {step}", flush=True)
        if abs(step) > 180_000:
            b += max(-b//5, min(b//5, step))
            continue
        radius = 2048+2*abs(step)
        low = LocalPrimes(lib, b, lower, radius)
        high = LocalPrimes(lib, int(q), (upper[1], upper[2]), 16*radius+4096)

        def at(x):
            state = low.state(x)
            value = x*(x+1)//2-state[1]
            return row(x, state, high.inverse_sum(value))

        left, right = low.lo, low.hi
        if not (at(left)["sign_witness"] > 0 > at(right)["sign_witness"]):
            b += step or 1
            continue
        while right-left > 1:
            mid = (left+right)//2
            if at(mid)["sign_witness"] > 0:
                left = mid
            else:
                right = mid
        if left in low.primes:
            left -= 1
        return [at(left), at(right)]
    raise ArithmeticError("Projected-direction locator did not converge")


def composite(x):
    if x % 2 == 0:
        return x > 2
    return any(x % d == 0 for d in range(3, isqrt(x)+1, 2))


def verify(rows, args):
    left, right = rows
    if not (0 < right["B"]-left["B"] <= 2 and right["j"] == left["j"]+1
            and left["sign_witness"] > 0 > right["sign_witness"]):
        raise ArithmeticError("The direction does not cross between consecutive nonprime ranks")
    for data in rows:
        b, q = data["B"], data["q"]
        if not composite(b) or composite(q):
            raise ArithmeticError("A recorded endpoint has the wrong primality")
        lower = (evaluate(args.primecount, b, "--deleglise-rivat"),
                 evaluate(args.primesum, b, "--deleglise_rivat", "-a4"))
        upper = (q, evaluate(args.primecount, q, "--deleglise-rivat"),
                 evaluate(args.primesum, q, "--deleglise_rivat", "-a4"))
        if data != row(b, lower, upper):
            raise ArithmeticError(f"Mismatch at lower cutoff {b}")
    if args.lmo:
        if evaluate(args.primesum, left["B"], "--lmo") != left["P_B"]:
            raise ArithmeticError("Independent LMO sum disagrees")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--primecount", required=True, type=Path)
    p.add_argument("--primesum", required=True, type=Path)
    p.add_argument("--primesieve", type=Path)
    p.add_argument("--dll-dir", action="append", type=Path, default=[])
    p.add_argument("--record", required=True, type=Path)
    p.add_argument("--find", action="store_true")
    p.add_argument("--lmo", action="store_true")
    args = p.parse_args()
    getcontext().prec = 70
    with ExitStack() as stack:
        if os.name == "nt":
            for folder in args.dll_dir:
                stack.enter_context(os.add_dll_directory(str(folder.resolve())))
        if args.find:
            if not args.primesieve:
                p.error("--find requires --primesieve")
            lib = ct.CDLL(str(args.primesieve.resolve()))
            lib.primesieve_generate_primes.argtypes = [ct.c_uint64, ct.c_uint64,
                                                       ct.POINTER(ct.c_size_t), ct.c_int]
            lib.primesieve_generate_primes.restype = ct.POINTER(ct.c_uint64)
            lib.primesieve_free.argtypes = [ct.c_void_p]
            rows = locate(args, lib)
        else:
            rows = json.loads(args.record.read_bytes())
        verify(rows, args)
        if args.find:
            args.record.write_text(json.dumps(rows, indent=2)+"\n", encoding="utf8")
        print(f"Verified opposite signs at lower cutoffs {rows[0]['B']} and {rows[1]['B']}.")


if __name__ == "__main__":
    main()
