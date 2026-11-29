"""Test primitive defects at or below a fixed integer at unrestricted height."""

import argparse
from fractions import Fraction as F
import json
from math import isqrt
from pathlib import Path

from check_exponential_labels import candidates, exclude
from check_log_windows import cell
from check_last_windows import refined


def low_band(limit,cap):
    cells=0
    leaves=[]
    def visit(a,b,depth):
        nonlocal cells
        cells+=1
        directions=cell(a,b,cap,refined,first_n=11)
        filtered=[(n,k,w) for n,k,w in directions if 0<2*n*(w-n)-k*k<=limit]
        if not filtered:
            return
        if depth==18:
            leaves.append((str(a),str(b),filtered))
            return
        mid=(a+b)/2
        visit(a,mid,depth+1)
        visit(mid,b,depth+1)
    for start in range(31,120):
        visit(F(start),F(start+1),0)
    return dict(cells=cells,remaining=leaves)


def high_band(n,limit):
    count=0
    fine=0
    for h,k,w,big_n in candidates(n,32,False,limit):
        count+=1
        if exclude(n,k,w,big_n,False,limit):
            fine+=1
    return dict(n=n,candidates=count,fine_checks=fine)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Use enabled assertions.")
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--limit",type=int,default=4096)
    cli.add_argument("--part",choices=["low","high"],required=True)
    cli.add_argument("--output",type=Path)
    opts=cli.parse_args()
    if not 484<opts.limit<=4096:
        cli.error("Choose a defect limit between 485 and 4096.")
    cap=isqrt((opts.limit-1)//4)
    if opts.part=="low":
        data=low_band(opts.limit,cap)
        print(data["cells"],len(data["remaining"]),flush=True)
    else:
        data=[]
        for n in range(11,cap+1):
            row=high_band(n,opts.limit)
            data.append(row)
            print(row,flush=True)
    if opts.output:
        opts.output.write_text(json.dumps(dict(defect_limit=opts.limit,data=data),indent=2)+"\n",
                               encoding="utf8")
