"""List all triangular/nonprime matches within a fixed tolerance and bracket
each triangular value by consecutive prime sums. Build the accompanying C
file as a shared library with libprimesieve (cc -O3 -shared -fPIC ... -lprimesieve).
"""
import argparse
import ctypes as c
import json
from concurrent.futures import ThreadPoolExecutor
from functools import cache
from math import isqrt, log, sqrt
from pathlib import Path
from subprocess import check_output


class State(c.Structure):
    _fields_ = [(s,c.c_uint64) for s in ("t","r","primes")]


def tri(n):
    return n*(n+1)//2


def guess_prime(value):
    if value<10**9:
        return max(2,isqrt(2*value))
    p = sqrt(value*log(value))
    for _ in range(4):
        L = 2*log(p)
        term = series = 1.0
        for j in range(1,14):
            term *= j/L
            series += term
        estimate = p*p*series/L
        p += (value-estimate)*log(p)/p
    return max(2,round(p))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("start",type=int)
    ap.add_argument("end",type=int)
    ap.add_argument("--radius",type=int,required=True)
    ap.add_argument("--primesum",type=Path,required=True)
    ap.add_argument("--library",type=Path,required=True)
    ap.add_argument("--output",type=Path,required=True)
    ap.add_argument("--jobs",type=int,default=6)
    args = ap.parse_args()
    if not (2<=args.start<args.end<=8_000_000_000_000_000 and
            0<=args.radius<args.start and 1<=args.jobs<=64):
        ap.error("invalid interval, tolerance or thread count")
    dll = c.CDLL(str(args.library.resolve()))
    u64 = c.c_uint64
    ptr = c.POINTER(u64)
    callback = c.CFUNCTYPE(None,u64,u64,c.c_int64)
    dll.scan_near.argtypes = [u64,u64,u64,c.POINTER(State),callback]
    dll.scan_near.restype = c.c_int
    dll.bracket_prime.argtypes = [u64,c.c_int,u64,u64,ptr,ptr,ptr]
    dll.bracket_prime.restype = c.c_int
    exe = str(args.primesum.resolve())

    @cache
    def prime_sum(b):
        return int(check_output([exe,str(b),"-t1"]))

    def initial(b):
        value = tri(b)-prime_sum(b)
        t = (isqrt(8*value+1)-1)//2
        if tri(t)<value:
            t += 1
        return t,tri(t)-value

    def bracket(hit):
        b,t,error = hit
        value = tri(t)
        p0 = guess_prime(value)
        for _ in range(5):
            ps = prime_sum(p0)
            delta = value-ps
            high,low = divmod(abs(delta),1<<64)
            p,below,above = u64(),u64(),u64()
            rc = dll.bracket_prime(p0,int(delta>0),high,low,c.byref(p),c.byref(below),c.byref(above))
            if rc==0:
                assert below.value+above.value==p.value and below.value>0
                return dict(b=b,t=t,tri_minus_nonprime=error,p_anchor=p0,sum_anchor=str(ps),
                            upper_prime=p.value,below=below.value,above=above.value)
            if rc!=3:
                raise ArithmeticError(f"prime enumeration failed at {p0}: {rc}")
            p0 = max(2,round(p0+delta*log(p0)/p0))
        raise ArithmeticError("prime anchor did not converge")

    jobs = min(args.jobs,args.end-args.start)
    ends = [args.start+(args.end-args.start)*i//jobs for i in range(jobs+1)]
    with ThreadPoolExecutor(jobs) as pool:
        anchors = dict(zip(ends,pool.map(initial,ends)))
        if args.radius>=anchors[args.start][0]//2:
            ap.error("the tolerance must be below half the starting triangular index")
        def scan(i):
            a,b = ends[i:i+2]
            state = State(*anchors[a])
            hits = []
            def record(endpoint,t,error):
                hits.append((endpoint,t,error))
            rc = dll.scan_near(a,b,args.radius,c.byref(state),callback(record))
            if rc or (state.t,state.r)!=anchors[b]:
                raise ArithmeticError(f"triangular state failed at {b}: {rc}")
            assert all(a<x<=b and abs(err)<=args.radius for x,t,err in hits)
            return hits,state.primes
        pieces = list(pool.map(scan,range(jobs)))
        hits = sorted(h for part,_ in pieces for h in part)
        assert len(hits)==len(set(hits))
        rows = list(pool.map(bracket,hits))
    result = dict(start_exclusive=args.start,end_inclusive=args.end,radius=args.radius,
                  primes_in_interval=sum(v for _,v in pieces),nonprime_sum_at_end=str(tri(args.end)-prime_sum(args.end)),
                  hits=rows)
    args.output.write_text(json.dumps(result,indent=2)+"\n",encoding="utf-8")
    print("pairs:",len(rows),"prime count:",result["primes_in_interval"],
          "minimum prime distance:",min((min(r["below"],r["above"]) for r in rows),default=None),flush=True)


if __name__=="__main__":
    main()
