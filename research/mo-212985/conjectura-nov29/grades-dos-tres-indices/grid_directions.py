"""Test simultaneous rational approximations of the three actual cutoffs."""

import argparse
import json
import sys
from collections import Counter
from fractions import Fraction as F
from functools import cache
from math import gcd, isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
PREVIOUS = HERE.parent / "escala-do-complemento"
sys.path.insert(0,str(PREVIOUS))
sys.path.insert(0,str(PREVIOUS/"auditoria"))
from check_scales import error, logarithm
from reverse_centers import inverse_enclosure

logarithm = cache(logarithm)
LOG_B = logarithm(F(47175000000000))[0]
LOG_P = logarithm(F(265393791432226))[0]
ETA = F(1,10**13)


def endpoints(low_share, high_share, frontier):
    assert 0 < low_share <= high_share < 1
    low = max(frontier, 1/high_share + F(49,100))
    high = 1/low_share + F(521,1000)
    if high <= low:
        return None
    middle = (high_share+low_share)/2
    width = (high_share-low_share)/2 + error(low,high)
    return inverse_enclosure(middle,low,high,width)


def sqrt_floor(x):
    return isqrt(x.numerator//x.denominator)


def run(limit, epsilon):
    assert 1 <= limit <= 100000 and 0 < epsilon <= F(1,1000)
    tau = epsilon/(1-2*epsilon)
    counts = Counter()
    survivors = []
    for a in range(1,(limit-1)//5+1):
        # (2t+1)/(4(B-t)) > 29 gives (t+1/2)/(B-t) > 58.
        for u in range(1,a//57+1):
            counts["lower_pairs"] += 1
            b = a+u
            drift = tau*u
            al, ah = a-drift, a+drift
            bl, bh = b-drift, b+drift
            wb = endpoints(1-(ah/bl)**2,1-(al/bh)**2,LOG_B)
            if wb is None:
                continue
            first, last = 5*a+1, limit
            while first <= last:
                pl = max(LOG_P,wb[0]+logarithm(F(first)/bh)[0])
                ph = wb[1]+logarithm(F(last)/bl)[1]+ETA
                first2 = max(first,sqrt_floor((pl-F(521,1000))*al**2))
                last2 = min(last,sqrt_floor((ph-F(49,100))*ah**2))
                if (first2,last2) == (first,last):
                    break
                first,last = first2,last2
            for s in range(first,last+1):
                if gcd(gcd(a,b),s) != 1:
                    continue
                counts["upper_trials"] += 1
                vp = endpoints((al/s)**2,(ah/s)**2,LOG_P)
                if vp is None:
                    continue
                gap_lo = logarithm(F(s)/bh)[0]
                gap_hi = logarithm(F(s)/bl)[1]+ETA
                if vp[1] < wb[0]+gap_lo or vp[0] > wb[1]+gap_hi:
                    continue
                survivors.append(dict(a=a,b=b,s=s))
    return dict(limit=limit,epsilon=str(epsilon),counts=dict(counts),
                survivors=sorted(survivors,key=lambda r:(r["s"],r["a"],r["b"])))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("limit",type=int)
    parser.add_argument("epsilon",type=F)
    parser.add_argument("--out",type=Path)
    parser.add_argument("--check",type=Path)
    args = parser.parse_args()
    report = run(args.limit,args.epsilon)
    if args.out:
        args.out.write_text(json.dumps(report,indent=1)+"\n",encoding="utf8")
    if args.check:
        assert report == json.loads(args.check.read_bytes())
    print(report["counts"],"survivors:", len(report["survivors"]),report["survivors"][:7])
