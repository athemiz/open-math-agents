"""Search all nonprime endpoints in (start, end] for triangular prefix sums.

Build the companion C file against libprimesieve, e.g. on Linux:
cc -O3 -fPIC -shared crivo_em_blocos.c -lprimesieve -o crivo-blocos.so
The primesum executable supplies exact endpoint states. The output lists
all triangular/nonprime pairs; the prime-prefix test is a separate step.
"""
import argparse
import ctypes as c
import json
from concurrent.futures import ThreadPoolExecutor
from functools import cache
from math import isqrt
from pathlib import Path
from subprocess import check_output


def triangular(n):
    return n * (n + 1) // 2


class State(c.Structure):
    _fields_ = [(name, c.c_uint64) for name in (
        "index", "residual", "primes", "rejected_blocks", "inspected_blocks")]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("start", "end"):
        parser.add_argument(name, type=int)
    parser.add_argument("--jobs", type=int, default=6)
    parser.add_argument("--width", type=int, default=2048)
    parser.add_argument("--library", required=True, type=Path)
    parser.add_argument("--primesum", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    if not (0 <= args.start < args.end <= 8_000_000_000_000_000 and
            1 <= args.width <= 8192 and 1 <= args.jobs <= 64 and
            (args.width+3)*args.end + 4*args.width**2 < 2**64):
        parser.error("range, width or worker count outside supported bounds")
    workers = min(args.jobs, args.end - args.start)
    limits = [args.start + (args.end - args.start) * i // workers for i in range(workers + 1)]
    dll = c.CDLL(str(args.library.resolve()))
    callback = c.CFUNCTYPE(None, c.c_uint64, c.c_uint64)
    scan = dll.scan_blocks
    scan.argtypes = [c.c_uint64, c.c_uint64, c.c_uint64, c.POINTER(c.c_uint64),
                     c.POINTER(State), callback]
    scan.restype = c.c_int

    @cache
    def ps(n):
        return int(check_output([str(args.primesum.resolve()), str(n), "-t1"]))

    def anchor(n):
        value = triangular(n) - ps(n)
        t = (isqrt(8 * value + 1) - 1) // 2
        if triangular(t) < value:
            t += 1
        return t, triangular(t) - value

    with ThreadPoolExecutor(workers) as pool:
        anchors = dict(zip(limits, pool.map(anchor, limits)))

        def run(i):
            lo, hi = limits[i:i+2]
            state = State(*anchors[lo])
            hits = []
            def record(endpoint, t):
                hits.append((endpoint, t))
            buf = (c.c_uint64 * args.width)()
            result = scan(lo, hi, args.width, buf, c.byref(state), callback(record))
            if result or (state.index, state.residual) != anchors[hi]:
                raise ArithmeticError(f"state check failed on ({lo}, {hi}], status {result}")
            if state.rejected_blocks + state.inspected_blocks != (hi-lo+args.width-1)//args.width:
                raise ArithmeticError("block count mismatch")
            return state, hits

        results = list(pool.map(run, range(workers)))
    hits = []
    for _, pairs in results:
        for b, t in pairs:
            value = triangular(t)
            if ps(b - 1) != ps(b) or triangular(b) - ps(b) != value:
                raise ArithmeticError(f"invalid hit at {b}")
            hits.append(dict(Endpoint=b, Index=t, Sum=str(value)))
    report = dict(start_exclusive=args.start, end_inclusive=args.end, width=args.width,
                  workers=workers, primes_in_interval=sum(s.primes for s,_ in results),
                  nonprime_sum_at_end=str(triangular(args.end) - ps(args.end)),
                  rejected_blocks=sum(s.rejected_blocks for s,_ in results),
                  inspected_blocks=sum(s.inspected_blocks for s,_ in results), hits=hits)
    args.output.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report), flush=True)


if __name__ == "__main__":
    main()
