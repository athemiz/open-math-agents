"""Locate a genuine slope crossing and check the resulting short interval directly."""
from argparse import ArgumentParser
from functools import cache
from math import isqrt
from pathlib import Path
from subprocess import check_output
import json


def triangular(t):
    return t*(t+1)//2


def work(ps, sieve):
    x, width, detune = 10**12, 10**11, 100
    half = width//2
    a = (8*x + half-1)//half

    @cache
    def summed(b):
        return int(check_output([str(ps),str(b),"-t2","--deleglise_rivat"]))

    def positive(b,q):
        disc = 8*(triangular(b)-summed(b))+1
        v = 4*q*q*b**3-disc*((q+a)**2*b+detune**2*a)
        return v >= 0 and v*v >= 4*disc**2*(q+a)**2*detune**2*a*b

    def first_q(b):
        lo, hi = 0, 1
        while not positive(b,hi):
            hi *= 2
        while lo+1 < hi:
            middle=(lo+hi)//2
            if positive(b,middle):
                hi=middle
            else:
                lo=middle
        return hi

    left, right = x,x+half
    q0, q1 = first_q(left), first_q(right)
    q=(q0+q1)//2
    assert positive(left,q) and not positive(right,q)
    while left+2 < right:
        middle=2*((left+right)//4)
        if positive(middle,q):
            left=middle
        else:
            right=middle
    base=left
    anchor=summed(base)
    assert anchor==int(check_output([str(ps),str(base),"-t2","--lmo"]))
    disc=8*(triangular(base)-anchor)+1
    radius=isqrt(4*base//(a*detune**2))
    # Select a block using the predicted linear phase only. Its true mass is
    # subsequently checked by enumerating every integer and prime in the block.
    scale=base**4
    intercept=(isqrt(disc*scale**2)-scale)//2
    step=isqrt(detune**2*a*scale**2//base)
    start=min(range(0,radius//2+2),key=lambda r:abs(2*((q*intercept+r*step)%scale)-scale))
    length=max(1,isqrt(base//a)//(16*detune))
    assert start+length <= radius
    primes=set(map(int,check_output([str(sieve),str(base+1),str(base+2*radius),"-p1","-q"]).split()))
    target=triangular(base)-anchor
    rank=0
    seen=[]
    for b in range(base,base+2*radius+1):
        if b>base and b not in primes:
            target+=b
            rank+=1
        if start<=rank<=start+length:
            t=(isqrt(8*target+1)-1)//2
            distance=min(target-triangular(t),triangular(t+1)-target)
            # Equivalent to dist(q*rho,Z)>=1/4. Locate the two closest
            # integers around q*rho, then square each nonnegative endpoint.
            squared=q*q*(8*target+1)
            floor_qrho=(isqrt(squared)-q)//2
            assert (4*floor_qrho+1+2*q)**2<=4*squared<=(4*floor_qrho+3+2*q)**2
            seen.append((b,distance))
    assert len(seen)>=length+1 and seen[-1][0]-seen[0][0]+1==len(seen)
    assert seen[0][0]>=x and seen[-1][0]<=x+width
    return dict(interval=[x,x+width],a=a,q=q,detuning_constant=detune,
                endpoint_denominators=[q0,q1],crossing_even_cutoffs=[left,right],
                prime_sum_at_anchor=str(anchor),relative_rank_interval=[start,start+length],
                excluded_physical_interval=[seen[0][0],seen[-1][0]],
                physical_positions=len(seen),minimum_distance_to_a_triangular=min(d for _,d in seen))


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("primesum",type=Path)
    parser.add_argument("primesieve",type=Path)
    parser.add_argument("output",type=Path)
    args=parser.parse_args()
    result=work(args.primesum,args.primesieve)
    args.output.write_text(json.dumps(result,indent=2)+"\n",encoding="utf8")
    print(result)
