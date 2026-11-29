"""Build coarse prime count and prime sum tables for the two interval tests."""

import argparse
import ctypes as ct
import json
import os
import subprocess
from bisect import bisect_right
from contextlib import nullcontext
from math import log
from pathlib import Path


HERE = Path(__file__).resolve().parent
START = 201_718_873_037_097
END = START + 2**30
UPPER_WIDTH = 2**22
LOWER_WIDTH = 2**16


def external(exe, n, flag):
    return int(subprocess.check_output([str(exe), str(n), flag, "-t1"]))


def triangle(n):
    return n*(n+1)//2


def independently_check(n, primecount, primesum):
    counts = [external(primecount,n,f) for f in ("--gourdon","--deleglise-rivat")]
    sums = [external(primesum,n,f) for f in ("--deleglise_rivat","--lmo")]
    assert counts[0] == counts[1] and sums[0] == sums[1]
    return [n, counts[0], sums[0]]


def fill_table(lib, left, right, width):
    """One call to primesieve supplies up to 64 small blocks at a time."""
    n, count, total = left
    rows = [left]
    while n < right:
        top = min(right, n+max(width, min(64*width, 2**23)))
        size = ct.c_size_t()
        data = lib.primesieve_generate_primes(n+1, top, ct.byref(size), 13)
        try:
            primes = data[:size.value]
        finally:
            lib.primesieve_free(data)
        lo = 0
        while n < top:
            n = min(n+width, top)
            hi = bisect_right(primes, n, lo)
            count += hi-lo
            total += sum(primes[lo:hi])
            rows.append([n,count,total])
            lo = hi
    return rows


def lower_cut(value, upper, primesum):
    """Use approximate Newton steps just to choose aligned cutoffs."""
    b = 36_000_000_000_000
    for _ in range(3):
        c = triangle(b)-external(primesum,b,"--deleglise_rivat")
        b += round((value-c)/(b*(1-1/log(b))))
    return (b//LOWER_WIDTH + (2 if upper else -1))*LOWER_WIDTH


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--library",type=Path,required=True)
    cli.add_argument("--primesum",type=Path,required=True)
    cli.add_argument("--primecount",type=Path,required=True)
    cli.add_argument("--output",type=Path,default=HERE/"prefix_anchor_table.json")
    args = cli.parse_args()
    lib_path = args.library.resolve()
    with os.add_dll_directory(str(lib_path.parent)) if os.name == "nt" else nullcontext():
        lib = ct.CDLL(str(lib_path))
        lib.primesieve_generate_primes.argtypes = [ct.c_uint64,ct.c_uint64,ct.POINTER(ct.c_size_t),ct.c_int]
        lib.primesieve_generate_primes.restype = ct.POINTER(ct.c_uint64)
        lib.primesieve_free.argtypes = [ct.c_void_p]
        primecount, primesum = args.primecount.resolve(), args.primesum.resolve()
        anchors = [independently_check(n,primecount,primesum) for n in (START,END)]
        upper = fill_table(lib,anchors[0],END,UPPER_WIDTH)
        assert upper[-1] == anchors[1]
        lo = lower_cut(anchors[0][2],False,primesum)
        hi = lower_cut(anchors[1][2],True,primesum)
        anchors = [independently_check(n,primecount,primesum) for n in (lo,hi)]
        lower = fill_table(lib,anchors[0],hi,LOWER_WIDTH)
        assert lower[-1] == anchors[1]
        assert triangle(lo)-lower[0][2] < upper[0][2]
        assert triangle(hi)-lower[-1][2] >= upper[-1][2]
    args.output.write_text(json.dumps({"columns":["cut","prime_count","prime_sum"],
        "upper":upper,"lower":lower},separators=(",",":"))+"\n",encoding="utf8")
    print("blocks",len(upper)-1,len(lower)-1,"upper",upper[0],upper[-1],"lower",lower[0],lower[-1])


if __name__ == "__main__":
    main()
