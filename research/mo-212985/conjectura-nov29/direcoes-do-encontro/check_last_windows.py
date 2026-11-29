"""Replay the coarse survivors with joint rational bounds on their full cells."""

import argparse
from fractions import Fraction as F
from functools import cache
import json
from math import factorial, floor
from pathlib import Path
import sys

from check_log_windows import cell, initial_enclosure, lower, upper

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"ranks"))
from primitive_determinant import envelopes, verify_constants


def smooth(w,degree):
    out=F(0)
    for h in reversed(range(16)):
        out=(out+F(factorial(h),degree**h))/w
    return out


@cache
def anchor(v,degree):
    lo,hi=initial_enclosure(F(v),F(v),degree)
    center=smooth(F(v),degree)
    return max(abs(center-lo),abs(hi-center))


def refined(a,b,degree):
    lo,hi=initial_enclosure(a,b,degree)
    second_lo,second_hi=envelopes(a,b,degree,True)
    lo,hi=max(lo,second_lo),min(hi,second_hi)
    if 40<=a and b<=43:
        v=31
        # Buthe's absolute theta bound of 1.95 sqrt(x).
        c=(F("3.9")*(1+F(1,v)) if degree==1 else F("10.4"))
        error=c/(v*F("2.7")**floor(a/2))
    elif 80<=a:
        v=60
        # Fiori--Kadiri--Swidinsky, Table 2, absolute relative theta error.
        c=(2+F(1,v)) if degree==1 else 5
        error=F("0.000000000012")*c/v
    else:
        return lower(lo),upper(hi)
    propagated=anchor(v,degree)/F("2.7")**min(100,floor(degree*(a-v)))
    remainder=F(factorial(16),degree**15)/((degree-F(17,v))*a**17)
    radius=propagated+remainder+error
    return lower(max(lo,smooth(b,degree)-radius)),upper(min(hi,smooth(a,degree)+radius))


def check(record,max_depth):
    scale=record["ticks_per_unit"]
    results=[]
    for row in record["directions"]:
        n,k,w=row["n"],row["k"],row["w"]
        leaves=[]
        def visit(a,b,depth):
            if (n,k,w) not in cell(a,b,n,refined):
                leaves.append(depth)
                return
            if depth>=max_depth:
                raise ValueError(f"Direction {(n,k,w)} still possible on {a} .. {b}")
            middle=(a+b)/2
            visit(a,middle,depth+1)
            visit(middle,b,depth+1)
        for a,b in row["interval_ticks"]:
            visit(F(a,scale),F(b,scale),0)
        results.append(dict(n=n,k=k,w=w,cells=len(leaves),maximum_depth=max(leaves)))
    return results


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Use enabled assertions.")
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--input",type=Path,default=HERE/"first-ten.json")
    cli.add_argument("--output",type=Path)
    cli.add_argument("--max-depth",type=int,default=14)
    options=cli.parse_args()
    verify_constants()
    result=check(json.loads(options.input.read_bytes()),options.max_depth)
    print(json.dumps(result))
    if options.output:
        options.output.write_text(json.dumps(result,indent=2)+"\n",encoding="utf8")
