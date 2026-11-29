"""Tight count and prime-mass enclosures on the remaining low determinant cells."""

from collections import defaultdict
from fractions import Fraction as F
from functools import cache
import json
from math import factorial, floor, isqrt
from pathlib import Path

from check_last_windows import smooth
from check_log_windows import cell, initial_enclosure, log_bounds, lower, upper

HERE=Path(__file__).resolve().parent
A=10**9
V_LO,V_HI=log_bounds(A)
FKS={20:"0.000089",25:"0.0000073",30:"0.00000060",35:"0.000000049",
     36:"0.000000030",44:"0.000000018",45:"0.000000012",46:"0.0000000071",
     47:"0.0000000045",48:"0.0000000029",49:"0.0000000018",50:"0.00000000114",
     51:"0.00000000072",52:"0.00000000046",53:"0.00000000029",54:"0.000000000181",
     55:"0.000000000114",56:"0.000000000072",57:"0.000000000046",
     58:"0.000000000029",59:"0.000000000019",60:"0.000000000012"}


def decay(x):
    # exp(-x) <= 1 / [2.718^floor(x) * sum_{j=0}^4 frac(x)^j/j!].
    if x<=0:
        return F(1)
    h=floor(x)
    f=x-h
    return 1/(F("2.718")**h*(1+f+f*f/2+f**3/6+f**4/24))


@cache
def anchor_record():
    # Count and sum integers after sieving by the smallest prime factor.
    values=sorted({A//i for i in range(1,isqrt(A)+1)}|set(range(1,isqrt(A)+1)),reverse=True)
    count={v:v-1 for v in values}
    mass={v:v*(v+1)//2-1 for v in values}
    for p in range(2,isqrt(A)+1):
        if count[p]==count[p-1]:
            continue
        base_count,base_mass=count[p-1],mass[p-1]
        for v in values:
            if v<p*p:
                break
            count[v]-=count[v//p]-base_count
            mass[v]-=p*(mass[v//p]-base_mass)
    return count[A],mass[A]


@cache
def anchor_radius(r):
    count,mass=anchor_record()
    exact=F(count,A) if r==1 else F(2*mass,A*A)
    return max(abs(exact-smooth(v,r)) for v in (V_LO,V_HI))


def eps(a,b):
    result=min(F(e) for v,e in FKS.items() if v<=a)
    if b<=F("43.7"):  # below log(10^19)
        result=min(result,F("1.95")*decay(a/2))
    return result


@cache
def yearly_eps(year):
    return eps(F(year),F(year+1))


def sharper(a,b,r):
    if not 31<=a<=b<=65:
        return initial_enclosure(a,b,r)
    lo,hi=initial_enclosure(a,b,r)
    propagation=decay(r*(a-V_HI))
    initial=propagation*anchor_radius(r)
    initial_boundary=propagation*r*F("1.95")/(isqrt(A)*V_LO)
    smooth_tail=F(factorial(16),r**15)/((r-17/V_LO)*a**17)
    boundary=r*eps(a,b)/a
    integral=F(0)
    # Integrate the derivative of the Chebyshev weight on single log units.
    for year in range(floor(V_LO),floor(b)+1):
        l=max(F(year),V_LO)
        h=min(F(year+1),b)
        if l>=h:
            continue
        error=yearly_eps(year) if h==year+1 else eps(l,h)
        decay_weight=decay(r*(a-h))
        integral+=error*decay_weight/(l**(3-r))
    if b<=F("43.7"):
        # The terminal theta error is negative. The signed derivative term
        # is negative for the count, positive for the sum.
        left=initial+boundary+(integral if r==1 else 0)
        right=initial+initial_boundary+smooth_tail+(integral if r==2 else 0)
    else:
        left=initial+boundary+integral
        right=initial+initial_boundary+smooth_tail+boundary+integral
    return lower(max(lo,smooth(b,r)-left)),upper(min(hi,smooth(a,r)+right))


def run():
    source=json.loads((HERE/"defect-low.json").read_bytes())
    intervals=defaultdict(list)
    for a,b,directions in source["data"]["remaining"]:
        for n,k,w in directions:
            pieces=intervals[(n,k,w)]
            if pieces and pieces[-1][1]==F(a):
                pieces[-1][1]=F(b)
            else:
                pieces.append([F(a),F(b)])
    result=[]
    for (n,k,w),ranges in sorted(intervals.items()):
        leaves=0
        remaining=[]
        def visit(a,b,depth):
            nonlocal leaves
            if (n,k,w) not in cell(a,b,n,sharper,first_n=n):
                leaves+=1
                return
            if depth==8:
                remaining.append([str(a),str(b)])
                return
            mid=(a+b)/2
            visit(a,mid,depth+1)
            visit(mid,b,depth+1)
        for a,b in ranges:
            visit(a,b,0)
        result.append(dict(n=n,k=k,w=w,excluded_cells=leaves,remaining=remaining))
        print((n,k,w),leaves,len(remaining),flush=True)
    return dict(anchor=anchor_record(),directions=result)


if __name__=="__main__":
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output",type=Path)
    options=parser.parse_args()
    if not __debug__:
        raise RuntimeError("Use enabled assertions.")
    result=run()
    if options.output:
        options.output.write_text(json.dumps(result,indent=2)+"\n",encoding="utf8")
    if any(row["remaining"] for row in result["directions"]):
        raise SystemExit("A closed interval still admits a primitive direction.")
