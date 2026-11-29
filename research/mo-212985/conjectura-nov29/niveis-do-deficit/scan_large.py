"""Run the streamed level sieve and verify the two final prime masses."""

import argparse
import ctypes
import json
from math import isqrt
import os
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
WORK = HERE.parents[1]


class Row(ctypes.Structure):
    _fields_ = [(n, ctypes.c_uint64) for n in ("k", "b", "p", "delta", "a0", "upper_sum")]


class Counts(ctypes.Structure):
    _fields_ = [(n, ctypes.c_uint64) for n in (
        "levels", "rational", "exact", "survivors", "lower_count", "lower_sum", "prime", "prime_sum")]


def run(args):
    if hasattr(os, "add_dll_directory"):
        dll_dir = os.add_dll_directory(str(args.dll_dir.resolve()))
    scan = ctypes.CDLL(str(args.library.resolve())).scan_levels
    scan.argtypes = [ctypes.c_uint64, ctypes.POINTER(Row), ctypes.c_uint64, ctypes.POINTER(Counts)]
    scan.restype = ctypes.c_int
    result, storage = Counts(), (Row * 256)()
    code = scan(args.stop, storage, len(storage), ctypes.byref(result))
    if code:
        raise ValueError(f"native verifier returned {code}")
    data = {n: getattr(result, n) for n, _ in Counts._fields_}
    data["lower_cutoff"] = args.stop
    records = []
    for row in storage[:result.survivors]:
        a = row.a0 - 2 * row.upper_sum
        numerator = a*a - row.b**2 * row.delta
        assert numerator % (4*row.p) == 0
        records.append(dict(level=row.k, lower=row.b, upper=row.p, delta=row.delta,
                            square=isqrt(row.delta)**2 == row.delta,
                            norm_over_prime=numerator // (4*row.p)))
    data["modular_survivors"] = records

    def value(tool, n, mode):
        return int(subprocess.check_output([str(tool), str(n), mode, "-t1"], text=True))

    for b, mass in ((args.stop, args.stop*(args.stop+1)//2-result.lower_sum),
                    (result.prime, result.prime_sum)):
        assert value(args.primesum, b, "-d") == value(args.primesum, b, "-l") == mass
    assert value(args.primecount, args.stop, "--gourdon") == (
        value(args.primecount, args.stop, "--deleglise-rivat")) == args.stop-result.lower_count
    return data


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run the verifier with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stop", type=int, default=800_000_000)
    parser.add_argument("--library", type=Path, default=HERE / "levels.dll")
    parser.add_argument("--dll-dir", type=Path, default=WORK / "msys-crivo/ucrt64/bin")
    parser.add_argument("--primesum", type=Path, default=WORK / "primesum-1.8/primesum.exe")
    parser.add_argument("--primecount", type=Path, default=WORK / "primecount-9.1/primecount.exe")
    parser.add_argument("--output", type=Path)
    parser.add_argument("--check", type=Path)
    args = parser.parse_args()
    result = run(args)
    if args.check:
        assert result == json.loads(args.check.read_text(encoding="utf-8"))
    encoded = json.dumps(result, indent=2) + "\n"
    if args.output:
        args.output.write_text(encoded, encoding="utf-8")
    print(encoded)
