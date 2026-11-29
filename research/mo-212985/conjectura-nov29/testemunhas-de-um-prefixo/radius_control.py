"""Check the full set of factor witnesses around a triangular upper crossing."""

from array import array
import argparse
from bisect import bisect_left, bisect_right
import json
from math import isqrt
import subprocess


def sieve(n):
    flags = bytearray([1])*(n+1)
    flags[:2] = bytes(2)
    for p in range(2,isqrt(n)+1):
        if flags[p]:
            flags[p*p::p] = bytes((n-p*p)//p+1)
    primes = array("I")
    sums = array("Q")
    mass = 0
    for p, flag in enumerate(flags):
        if flag:
            mass += p
            primes.append(p)
            sums.append(mass)
    return flags,primes,sums


def control(q, flags, primes, sums):
    t = 2*q
    assert flags[q] and flags[t+1]
    y = q*(t+1)
    center = bisect_left(sums,y)
    assert sums[center-1] < y < sums[center]
    mods = [m for m in (q,t+1) if sums[center] % m != 0]
    assert mods
    # Both nontrivial target factors are prime. A modulus detects the miss
    # precisely when it divides the neighboring prefix and not the center.
    best = None
    for rank0, s in enumerate(sums):
        if best is not None and rank0 > center+best[0]:
            break
        for m in mods:
            if s % m == 0:
                key = (abs(rank0-center),rank0,m)
                if best is None or key < best:
                    best = key
    if best is None or center+best[0] >= len(sums):
        return None
    radius,k,m = best
    def nonprime_sum(b):
        return b*(b+1)//2 - sums[bisect_right(primes,b)-1]
    lo,hi = 2,t*2
    while lo < hi:
        mid = (lo+hi)//2
        if nonprime_sum(mid)<y:
            lo = mid+1
        else:
            hi = mid
    assert nonprime_sum(lo-1)<y<nonprime_sum(lo)
    return dict(t=t,y=y,p=primes[center],center_rank=center+1,
                center_prefix=sums[center],target_factors=[q,t+1],radius=radius,
                lag=k-center,neighbor=primes[k],neighbor_prefix=sums[k],modulus=m,
                first_lower_cutoff_above=lo,lower_value_before=nonprime_sum(lo-1),
                lower_value_after=nonprime_sum(lo))


def external_check(row, primesieve, primesum, primecount):
    p = row["p"]
    q = row["neighbor"]
    def direct(binary, x, mode):
        return int(subprocess.check_output([binary,str(x),mode,"-t1"],text=True))
    for x,s in [(p,row["center_prefix"]),(q,row["neighbor_prefix"])]:
        assert direct(primesum,x,"--deleglise_rivat")==direct(primesum,x,"--lmo")==s
    for x,i in [(p,row["center_rank"]),(q,row["center_rank"]+row["lag"])]:
        assert direct(primecount,x,"--gourdon")==direct(primecount,x,"--deleglise-rivat")==i
    for x,s in [(row["first_lower_cutoff_above"]-1,row["lower_value_before"]),
                (row["first_lower_cutoff_above"],row["lower_value_after"])]:
        assert x*(x+1)//2-direct(primesum,x,"--lmo")==s
    stream = subprocess.check_output([primesieve,"2",str(q),"--print","--quiet"])
    acc = 0
    witnesses = []
    center_rank = row["center_rank"]
    for rank,tok in enumerate(stream.split(),start=1):
        acc += int(tok)
        for m in row["target_factors"]:
            if acc%m==0 and row["center_prefix"]%m:
                witnesses.append((abs(rank-center_rank),rank-center_rank,m))
    assert acc==row["neighbor_prefix"]
    assert min(witnesses)==(row["radius"],row["lag"],row["modulus"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--primesieve")
    parser.add_argument("--primesum")
    parser.add_argument("--primecount")
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Run the verifier with assertions enabled.")
    row = control(499_979,*sieve(24_000_000))
    assert row and row["radius"]==997_772 and row["lag"]==997_772
    if any((args.primesieve,args.primesum,args.primecount)):
        if not all((args.primesieve,args.primesum,args.primecount)):
            parser.error("The independent run requires all three executable paths.")
        external_check(row,args.primesieve,args.primesum,args.primecount)
    print(json.dumps(row,indent=2))
