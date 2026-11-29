"""Enclose all anchored primitive directions on continuous logarithmic bands."""

import argparse
from fractions import Fraction as F
from functools import cache
from math import ceil, floor, gcd, isqrt
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"intervalos-entre-triplas"))
from check_unit_increment import log_bounds

SCALE = 10**64


def lower(x):
    return F(floor(x*SCALE),SCALE)


def upper(x):
    return F(ceil(x*SCALE),SCALE)


def sqrt_lo(x):
    return F(isqrt(floor(x*SCALE*SCALE)),SCALE)


@cache
def log_tick(k):
    return log_bounds(F(k,100))

def log_q(x):
    k=floor(100*x)
    base=F(k,100)
    a,b=log_tick(k)
    t=(x-base)/base
    third=t-t*t/2+t**3/3
    return lower(a+third-t**4/4),upper(b+third)


COUNT_UP=tuple(map(F,("1","1","3.024334","12.975666","71.048668","461.364417856444","4331.1")))
COUNT_LO=tuple(map(F,("1","1","2.975666","13.024334","70.951332","460.634397856444","3444.031844143556")))

def prime_count(u,upper_end):
    total=0
    for c in reversed(COUNT_UP if upper_end else COUNT_LO):
        total=(total+c)*u
    assert 0<total<1
    value=u/(1-total)
    return upper(value) if upper_end else lower(value)


def prime_mass(u,upper_end):
    return u+(u*u+u**3)/2+(F(21,25) if upper_end else F(33,50))*u**4+F(3,2)*u**5+F(15,4)*u**6


def initial_enclosure(a,b,degree):
    bound=prime_count if degree==1 else prime_mass
    return bound(1/b,False),bound(1/a,True)


def cell(l,r,cap,enclose=initial_enclosure,first_n=1):
    # With qu < r, the initial upper mass exceeds (3r+30)/(2r).
    assert 31 <= l < r
    tiny=F(1,10**max(13,min(80,floor(l/3))))
    vl,vu=enclose(l,r,2)
    cl,cu=1-vu,1+tiny-vl
    ql,qu=F(1),F(isqrt(3*ceil(r)+30)+1)
    assert qu < r and qu*qu>3*r+30
    for _ in range(5):
        pl=l+log_q(ql)[0]
        pu=r+log_q(qu)[1]
        mass_lo,mass_hi=enclose(pl,pu,2)
        ql=max(ql,sqrt_lo(cl/mass_hi))
        qu=min(qu,sqrt_lo(cu/mass_lo)+F(1,SCALE))
    pl=l+log_q(ql)[0]
    pu=r+log_q(qu)[1]
    count_lo,count_hi=enclose(pl,pu,1)
    il=lower(ql*count_lo-5*tiny)
    iu=upper(qu*count_hi)
    # g/B = V(B)/(1+1/B+t/B). From (t+1/2)^2/B^2 = 2C(B)/B^2 + 1/(4B^2).
    tl=sqrt_lo(cl)-tiny
    tu=sqrt_lo(cu+tiny*tiny/4)+F(1,SCALE)
    gl,gu=lower(vl/(1+tiny+tu)),upper(vu/(1+tl))
    count_lo,count_hi=enclose(l,r,1)
    dl=lower(count_lo-gu-2*tiny)
    du=upper(count_hi-gl)
    wl,wu=lower(tl-7*tiny),upper(tu)
    assert min(il,dl,wl)>0
    out=[]
    for n in range(first_n,cap+1):
        for k in range(ceil(n*il/du),floor(n*iu/dl)+1):
            wmin=max(ceil(n*wl/du),ceil(k*wl/iu))
            wmax=min(floor(n*wu/dl),floor(k*wu/il))
            for w in range(wmin,wmax+1):
                if gcd(gcd(n,k),w)==1:
                    out.append((n,k,w))
    return out


def calculate(step,maximum,cap):
    # Each segment in the output is a union of closed cells where the same
    # primitive direction survives. Every omitted cell excludes it.
    intervals={}
    def visit(ix,end):
        options=cell(F(ix,step),F(end,step),cap)
        if options and end-ix>1:
            middle=(ix+end)//2
            visit(ix,middle)
            visit(middle,end)
            return
        for key in options:
            segments=intervals.setdefault(key,[])
            if segments and segments[-1][1]==ix:
                segments[-1][1]=end
            else:
                segments.append([ix,end])
    for k in range(31,maximum):
        visit(k*step,(k+1)*step)
    return dict(log_band=[31,maximum],ticks_per_unit=step,maximum_n=cap,
                directions=[dict(n=n,k=k,w=w,interval_ticks=ranges)
                            for (n,k,w),ranges in sorted(intervals.items())])


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--step",type=int,default=10**7)
    parser.add_argument("--maximum",type=int,default=10000)
    parser.add_argument("--cap",type=int,default=3)
    parser.add_argument("--output",type=Path)
    options=parser.parse_args()
    result=calculate(options.step,options.maximum,options.cap)
    if options.output:
        options.output.write_text(json.dumps(result,indent=2)+"\n",encoding="utf8")
    for n in range(1,options.cap+1):
        selected=[r for r in result["directions"] if r["n"]==n]
        print(n,len(selected),min((a for row in selected for a,_ in row["interval_ticks"]),default=None))
