"""Enumerate all triangular targets within a fixed radius of a nonprime prefix."""

import argparse
import ctypes
import json
import subprocess
from concurrent.futures import ThreadPoolExecutor
from math import isqrt
from pathlib import Path


class BlockState(ctypes.Structure):
    _fields_ = [(field, ctypes.c_uint64) for field in
                ("index", "residual", "primes", "rejected", "inspected")]


def triangular(n):
    return n * (n + 1) // 2


def run(start, end, radius, width, jobs, library, primesum):
    if not (1 <= width <= 8192 and 1 <= jobs <= 64 and 0 <= radius < start < end):
        raise ValueError("Invalid interval or scan parameters")
    # At most one candidate triangular index on either side is needed here.
    if end > 8_000_000_000_000_000 or end * (width + 3) + 4 * width**2 >= 2**64:
        raise ValueError("Interval exceeds the integer arithmetic of the block kernel")
    workers = min(end - start, jobs)
    cuts = [start + (end - start) * i // workers for i in range(workers + 1)]
    lib = ctypes.CDLL(str(library.resolve()))
    callback = ctypes.CFUNCTYPE(None, ctypes.c_uint64, ctypes.c_uint64, ctypes.c_int64)
    u64 = ctypes.c_uint64
    scan = lib.scan_blocks_near
    scan.argtypes = [u64, u64, u64, ctypes.POINTER(u64), ctypes.POINTER(BlockState), u64, callback]
    scan.restype = ctypes.c_int

    def anchor(cut):
        ps = int(subprocess.check_output([str(primesum.resolve()), str(cut), "-t1"]))
        value = triangular(cut) - ps
        n = (isqrt(8 * value + 1) - 1) // 2
        n += triangular(n) < value
        return n, triangular(n) - value

    with ThreadPoolExecutor(workers) as pool:
        anchors = dict(zip(cuts, pool.map(anchor, cuts)))
        if radius >= anchors[start][0] // 2:
            raise ValueError("Radius too large for the first triangular index")

        def piece(bounds):
            lo, hi = bounds
            state = BlockState(*anchors[lo])
            rows = []
            def record(b, t, diff):
                rows.append([b, t, diff])
            status = scan(lo, hi, width, (u64 * width)(), ctypes.byref(state),
                          radius, callback(record))
            if status or (state.index, state.residual) != anchors[hi]:
                raise ArithmeticError(f"State mismatch at {hi}, kernel code {status}")
            if state.rejected + state.inspected != (hi - lo + width - 1) // width:
                raise ArithmeticError("Mismatch in the number of blocks")
            if len(set(map(tuple, rows))) != len(rows):
                raise ArithmeticError("Repeated lower pair")
            if not all(lo < b <= hi and abs(d) <= radius for b, _, d in rows):
                raise ArithmeticError("Candidate outside the search range")
            return dict(lo=lo, hi=hi, prime_count=state.primes, rejected=state.rejected,
                        inspected=state.inspected, rows=sorted(rows))

        parts = list(pool.map(piece, zip(cuts, cuts[1:])))
    return dict(start=start, end=end, radius=radius, width=width, pieces=parts)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("start", type=int)
    parser.add_argument("end", type=int)
    parser.add_argument("--radius", type=int, required=True)
    parser.add_argument("--width", type=int, default=2048)
    parser.add_argument("--jobs", type=int, default=3)
    for name in ("library", "primesum", "output"):
        parser.add_argument("--" + name, type=Path, required=True)
    args = parser.parse_args()
    result = run(args.start, args.end, args.radius, args.width, args.jobs,
                 args.library, args.primesum)
    args.output.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(f"Checked {len(result['pieces'])} pieces and found "
          f"{sum(len(p['rows']) for p in result['pieces'])} pairs.")
