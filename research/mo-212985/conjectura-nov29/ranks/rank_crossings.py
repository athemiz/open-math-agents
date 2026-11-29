"""Find or independently certify consecutive cutoffs bracketing lower-rank rays."""

import argparse
from bisect import bisect_left
import ctypes
import json
from math import exp, isqrt, log
import os
from pathlib import Path
import subprocess


def prefix(n, executable, algorithm):
    return int(subprocess.check_output([str(executable), str(n), algorithm, "-t1"]))


def prime_interval(library, left, right):
    count = ctypes.c_size_t()
    data = library.primesieve_generate_primes(left, right, ctypes.byref(count), 13)
    if not data and count.value:
        raise RuntimeError("Could not generate the prime interval")
    try:
        return [data[i] for i in range(count.value)]
    finally:
        library.primesieve_free(data)


def exact_value(b, prime_count, prime_sum, m):
    rank = b - prime_count
    mass = b * (b + 1) // 2 - prime_sum
    return m*m*(8*mass + 1) - (2*m+1)**2 * rank**2


def local_crossing(m, x, pi_x, p_x, radius, library):
    lo, hi = x-radius, x+radius
    primes = prime_interval(library, lo, hi)
    cut = bisect_left(primes, x + 1)
    count, total = pi_x-cut, p_x-sum(primes[:cut])
    previous = None
    index = 0
    for b in range(lo, hi+1):
        if index < len(primes) and b == primes[index]:
            count += 1
            total += b
            index += 1
            continue
        e = exact_value(b, count, total, m)
        row = {"B": b, "pi": count, "P": total, "E": e}
        if e == 0:
            return [row]
        if previous is not None and previous["E"] > 0 > e:
            return [previous, row]
        previous = row
    return None


def find(m, options, library):
    x = round(exp(m + 2.25 + 1.3125/(m+2.25)))
    for _ in range(15):
        count = prefix(x, options.primecount, "--gourdon")
        total = prefix(x, options.primesum, "--deleglise_rivat")
        e = exact_value(x, count, total, m)
        rank = x-count
        increment = 8*m*m*(x+1) - (2*m+1)**2*(2*rank+1)
        if increment >= 0:
            raise ArithmeticError("Locator is outside the decreasing region")
        rank_delta = e // (-increment)
        physical_delta = round(rank_delta/(1-1/log(x)))
        if abs(physical_delta) <= 250_000:
            rows = local_crossing(m, x, count, total,
                                  512 + 2*abs(physical_delta), library)
            if rows is not None:
                return rows
        x += physical_delta or 1
    raise RuntimeError(f"Locator failed for denominator {m}")


def composite(n):
    if n % 2 == 0:
        return n > 2
    return any(n % d == 0 for d in range(3, isqrt(n)+1, 2))


def verify(m, rows, options):
    if len(rows) != 2:
        raise ArithmeticError(f"An equality or malformed bracket needs review for m={m}")
    a, b = rows
    if not 1 <= b["B"] - a["B"] <= 2:
        raise ArithmeticError("The proposed gap exceeds the gap between consecutive nonprimes")
    count = prefix(a["B"], options.primecount, "--deleglise-rivat")
    total = prefix(a["B"], options.primesum, "--lmo")
    for row in rows:
        cutoff = row["B"]
        if row is b:
            for integer in range(a["B"]+1, cutoff):
                if composite(integer):
                    raise ArithmeticError("An intervening integer is nonprime")
                count += 1
                total += integer
        actual = exact_value(cutoff, count, total, m)
        if not composite(cutoff) or (count, total, actual) != (row["pi"], row["P"], row["E"]):
            raise ArithmeticError(f"Rank or mass mismatch at {cutoff}")
    if not (a["B"] < b["B"] and a["E"] > 0 > b["E"]
            and b["B"]-b["pi"] == a["B"]-a["pi"]+1):
        raise ArithmeticError("The two nonprime ranks do not bracket a crossing")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--primesum", type=Path, required=True)
    p.add_argument("--primecount", type=Path, required=True)
    p.add_argument("--primesieve", type=Path)
    p.add_argument("--dll-dir", type=Path, action="append", default=[])
    p.add_argument("--certificate", type=Path, required=True)
    p.add_argument("--find", type=int, nargs="+")
    args = p.parse_args()
    dll_paths = [os.add_dll_directory(str(d.resolve())) for d in args.dll_dir] if os.name == "nt" else []
    if args.find:
        if args.primesieve is None:
            p.error("--find needs --primesieve")
        lib = ctypes.CDLL(str(args.primesieve.resolve()))
        lib.primesieve_generate_primes.argtypes = [ctypes.c_uint64, ctypes.c_uint64,
                                                  ctypes.POINTER(ctypes.c_size_t), ctypes.c_int]
        lib.primesieve_generate_primes.restype = ctypes.POINTER(ctypes.c_uint64)
        lib.primesieve_free.argtypes = [ctypes.c_void_p]
        rows = {}
        for m in args.find:
            result = find(m, args, lib)
            verify(m, result, args)
            rows[str(m)] = result
            args.certificate.write_text(json.dumps(rows, indent=2) + "\n", encoding="utf8")
            print(f"m={m}: {result[0]['B']} and {result[-1]['B']} verified", flush=True)
    else:
        rows = json.loads(args.certificate.read_bytes())
        for denominator, result in rows.items():
            verify(int(denominator), result, args)
        print(f"Verified {len(rows)} brackets.")
    for handle in dll_paths:
        handle.close()


if __name__ == "__main__":
    main()
