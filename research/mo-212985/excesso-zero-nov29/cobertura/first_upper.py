"""Locate the first prime prefix strictly above the last tested nonprime sum."""

import argparse
import ctypes
import json
import subprocess
from math import log
from pathlib import Path


def locate(cut, primesum, library):
    def total(n, mode="--deleglise_rivat"):
        return int(subprocess.check_output([str(primesum), str(n), "-t1", mode]))

    value = cut * (cut + 1) // 2 - total(cut)
    assert value == cut * (cut + 1) // 2 - total(cut, "--lmo")
    wanted = value + 1
    # The analytic guess only seeds the iteration. The two sums at p-1 and p
    # certify the final cutoff, including any unexpectedly close crossing.
    p0 = max(2, round((wanted * log(wanted)) ** 0.5))
    u64 = ctypes.c_uint64
    fn = ctypes.CDLL(str(library)).bracket_prime
    fn.argtypes = [u64, ctypes.c_int, u64, u64, *(3 * [ctypes.POINTER(u64)])]
    fn.restype = ctypes.c_int
    for _ in range(12):
        delta = wanted - total(p0)
        if abs(delta) < 1_000_000 * p0:
            p, below, above = u64(), u64(), u64()
            rc = fn(p0, int(delta > 0), *divmod(abs(delta), 1 << 64),
                    ctypes.byref(p), ctypes.byref(below), ctypes.byref(above))
            if rc == 0:
                left, right = wanted - below.value, wanted + above.value
                assert right - left == p.value and left <= value < right
                for mode in ("--deleglise_rivat", "--lmo"):
                    assert left == total(p.value - 1, mode) and right == total(p.value, mode)
                return dict(cut=cut, bound=str(value), first_upper=p.value,
                            preceding_sum=str(left), first_sum_above=str(right))
            if rc != 3:
                raise RuntimeError(f"Prime bracket failed with status {rc}")
        p0 = max(2, round(p0 + delta * log(p0) / p0))
    raise ArithmeticError("Upper seed did not converge")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cut", type=int)
    for name in ("library", "primesum", "output"):
        parser.add_argument("--" + name, type=Path, required=True)
    args = parser.parse_args()
    result = locate(args.cut, args.primesum.resolve(), args.library.resolve())
    args.output.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(result)
