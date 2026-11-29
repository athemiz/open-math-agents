"""Enumerate determinant labels using certified exponential intervals."""

import argparse
from fractions import Fraction as F
from functools import cache
from math import gcd
import json
from pathlib import Path

from check_last_windows import refined
from check_log_windows import cell, log_bounds


def ceil_div(a,b):
    return -((-a)//b)


@cache
def exp_step(den,scale):
    """Contain exp(1/den) times scale using a positive Taylor series."""
    term=F(1)
    total=term
    h=0
    while term*scale>=F(1,10):
        h+=1
        term/=h*den
        total+=term
    lo=total*scale
    hi=(total+2*term/((h+1)*den))*scale
    return lo.numerator//lo.denominator,ceil_div(hi.numerator,hi.denominator)


def candidates(n,height,bridge,defect=None):
    bits=2*height+128
    scale=1<<bits
    den=4*n*n
    rl,ru=exp_step(den,scale)
    ll,uu=exp_step(4,scale)
    lo,hi=2*n*ll,2*n*uu
    labels=2*n*n*height if defect is None else defect
    for h in range(1,labels+1):
        lo=lo*rl>>bits
        hi=ceil_div(hi*ru,scale)
        if defect is not None and 5*h<=39*n*n:
            continue  # (1) and N>117 force S>1.95.
        # C=2n exp(h/(4n^2)+1/4). The certified radius is
        # 6 n^2 (h/(4n^2)+4)^2/C on either side, or 10 in the lower band.
        low_start=bridge or defect is not None
        factor=5 if low_start else 3
        radius=ceil_div(factor*(h+16*n*n)**2*(1<<(2*bits)),8*n*n*lo)
        first=max((20 if low_start else 188)*n,ceil_div(lo-radius,scale))
        last=(hi+radius)>>bits
        for k in range(first,last+1):
            j,rem=divmod(k*k+h,2*n)
            if rem or gcd(gcd(j,k),n)!=1:
                continue
            big_n=F(j,2*n)
            in_band=big_n+3>(120 if low_start else 10000)
            if bridge:
                in_band=in_band and big_n+2<10000
            if in_band:
                yield h,k,j+n,big_n


def exclude(n,k,w,big_n,bridge,defect=None):
    m=F(k,2*n)
    s=big_n-m*m
    correction=s+F(1,4)+(s+F(1,2))**2/m**2
    log_lo,log_hi=log_bounds(big_n)
    error=(10+F(3,10)*log_hi)/big_n
    if correction+error<log_lo/2 or correction-error>log_hi/2:
        return 0
    base=big_n+F(9,4)
    a=max(F(120 if bridge or defect is not None else 10000),base+F(9,10)/(big_n+3))
    b=base+F(21,10)/(big_n+2)
    if bridge:
        b=min(b,F(10000))
    if a>=b:
        return 0
    def visit(l,r,d):
        if (n,k,w) not in cell(l,r,n,refined,first_n=n):
            return 1
        if d>=25:
            raise ValueError(f"Surviving direction {(n,k,w)} near log B={big_n}")
        mid=(l+r)/2
        return visit(l,mid,d+1)+visit(mid,r,d+1)
    return visit(a,b,0)


def run(n,height,bridge):
    total=0
    fine=[]
    for h,k,w,big_n in candidates(n,height,bridge):
        total+=1
        leaves=exclude(n,k,w,big_n,bridge)
        if leaves:
            fine.append(dict(h=h,k=k,w=w,cells=leaves))
    return dict(n=n,labels=2*n*n*height,integer_candidates=total,fine_checks=fine)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Use enabled assertions.")
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--height",type=int,default=1024)
    cli.add_argument("--cap",type=int,default=10)
    cli.add_argument("--bridge",action="store_true",help="cover 120 <= log B <= 10000")
    cli.add_argument("--output",type=Path)
    opts=cli.parse_args()
    if opts.bridge:
        opts.height=10
    if opts.height<10 or opts.cap<1:
        cli.error("The height must be at least ten and the cap positive.")
    results=[]
    for n in range(1,opts.cap+1):
        row=run(n,opts.height,opts.bridge)
        results.append(row)
        print(n,row["labels"],row["integer_candidates"],len(row["fine_checks"]),flush=True)
    if opts.output:
        band=dict(minimum_log=120,maximum_log=10000) if opts.bridge else dict(
            minimum_log=10000,maximum_log_log=opts.height)
        opts.output.write_text(json.dumps(dict(band=band,rows=results),indent=2)+"\n",encoding="utf8")
