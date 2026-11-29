"""Resolve candidate nonprime ranks using actual primes, with a separate factor scan."""
from argparse import ArgumentParser
from bisect import bisect_left, bisect_right
from itertools import accumulate
from math import isqrt
import json
from pathlib import Path
from subprocess import check_output

from pivot_sieve244_decimal_horizons import Tube, triangle


def floor_index(y):
    return (isqrt(8*y+1)-1)//2


def possible(tube, start, stop):
    if tube.refined_empty(start, stop, "brun_titchmarsh"):
        return
    if start == stop:
        yield start
        return
    middle = (start+stop)//2
    yield from possible(tube, start, middle)
    yield from possible(tube, middle+1, stop)


def constant_prime_sum_hits(lo, hi, prime_sum):
    if lo>hi:
        return
    tv = triangle(lo)-prime_sum
    ti = floor_index(tv)
    largest = lo-ti-int(triangle(ti)<tv)
    smallest = hi-floor_index(triangle(hi)-prime_sum)
    for d in range(max(1,smallest),largest+1):
        cofactor, rem = divmod(2*prime_sum,d)
        twice_b = cofactor+d-1
        if rem==0 and twice_b%2==0 and 2*lo <= twice_b <= 2*hi:
            b = twice_b//2
            yield b,b-d


def check_row(row, sieve, multiplier):
    base, anchor = row["base"],row["published_prime_sum"]
    r0 = row["refined_brun_titchmarsh"]["unresolved_candidate_rank"]
    target = r0*multiplier
    stop = base+target*11//10+1000
    def offsets(stop):
        data=check_output([str(sieve),str(base+1),str(stop),"-p1","-q","-t1"])
        return [int(p)-base for p in data.split()]
    primes = offsets(stop)
    if stop-base-len(primes)<target:
        stop=base+2*target
        primes=offsets(stop)
    assert stop-base-len(primes)>=target
    assert all(p<q for p,q in zip(primes,primes[1:]))
    before=[p-i for i,p in enumerate(primes,1)]
    cumulative=[0,*accumulate(primes)]
    def cutoff(rank):
        k=bisect_left(before,rank)
        b=base+rank+k
        assert bisect_right(primes,b-base)==k and b-base not in primes[max(0,k-1):k+1]
        return b,k
    end,nprimes=cutoff(target)
    tube=Tube(base,anchor)
    c0=triangle(base)-anchor
    records=[]
    hits=[]
    for r in possible(tube,1,target):
        b,k=cutoff(r)
        y=triangle(b)-(anchor+base*k+cumulative[k])
        moment=y-c0-r*base-triangle(r)
        assert moment==r*k-cumulative[k]+triangle(k)
        t=floor_index(y)
        if y-triangle(t)>triangle(t+1)-y:
            t+=1
        delta=y-triangle(t)
        records.append(dict(rank=r,cutoff=str(b),index=t,prime_count=k,
                            omission_moment=str(moment),required_moment=str(moment-delta),
                            signed_distance=str(delta)))
        if delta==0:
            hits.append((b,t))
    independent=[]
    last,total=base,anchor
    for off in primes[:nprimes]:
        p=base+off
        independent.extend(constant_prime_sum_hits(last+1,p-1,total))
        total+=p
        last=p
    independent.extend(constant_prime_sum_hits(last+1,end,total))
    assert hits==independent
    assert total==anchor+base*nprimes+cumulative[nprimes]
    assert any(row["rank"]==r0 for row in records)
    return dict(exponent=row["exponent"],base=str(base),end=str(end),old_unresolved_rank=r0,
                nonprime_ranks=target,new_ranks=target-r0+1,primes=nprimes,
                prime_sum_at_end=str(total),nonprime_sum_at_end=str(triangle(end)-total),
                possible_ranks=records,actual_hits=hits)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("record",type=Path)
    parser.add_argument("primesieve",type=Path)
    parser.add_argument("output",type=Path)
    parser.add_argument("--exponents",type=int,nargs="+",default=[15,16,17,18,19])
    parser.add_argument("--multiplier",type=int,default=4)
    args=parser.parse_args()
    src=json.loads(args.record.read_bytes())["rows"]
    if not set(args.exponents)<=set(range(15,20)) or args.multiplier<1:
        parser.error("The 64-bit prime sieve supports the selected anchors 10^15 to 10^19.")
    result=[]
    for row in src:
        if row["exponent"] in args.exponents:
            rec=check_row(row,args.primesieve,args.multiplier)
            print(rec["exponent"],rec["end"],len(rec["possible_ranks"]),rec["actual_hits"],flush=True)
            result.append(rec)
    args.output.write_text(json.dumps(result,indent=2)+"\n",encoding="utf8")
