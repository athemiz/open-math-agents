"""Invert the reciprocal difference directly at each pure upper factor."""

from argparse import ArgumentParser
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction
import json
from pathlib import Path


HERE = Path(__file__).resolve().parent
LOW = 2**24


def log_bounds(s, c):
    with localcontext() as ctx:
        ctx.prec = 65
        x, y = Decimal(s).ln(), Decimal(c).ln()
        return Fraction(x.next_minus())-Fraction(y.next_plus()), Fraction(x.next_plus())-Fraction(y.next_minus())


def ratio_difference(h, J, U, sign):
    d, c = J-h, J+h
    s = 2*U+sign*d
    return Fraction(s*s,d*d)-Fraction(c*c,4*h*J)


def first_less_than(h, U, sign, lo, end, bound):
    while lo < end:
        mid = (lo+end)//2
        if ratio_difference(h,mid,U,sign) < bound:
            end = mid
        else:
            lo = mid+1
    return lo


def verify(bases):
    counts = Counter()
    survivors = []
    for a, cap in bases:
        for h in (1,2):
            value = a
            while h*value*value < 1 << (3*cap):
                for U in (value,2*value):
                    end = min(1 << cap, (U+1)//2)
                    if end <= LOW:
                        continue
                    for sign in (-1,1):
                        counts["upper_choices"] += 1
                        # log(s/c) lies in (0,100) for the stored caps (up to 53).
                        lo = first_less_than(h,U,sign,LOW,end,101)
                        stop = first_less_than(h,U,sign,lo,end,-1)
                        if stop <= lo:
                            continue
                        # s/c decreases with J for either placement since U>2J.
                        low = log_bounds(2*U+sign*(stop-1-h),stop-1+h)[0]
                        high = log_bounds(2*U+sign*(lo-h),lo+h)[1]
                        # At the lower endpoint R_B>J/(4h) and R_p>1 are
                        # sharpened by R_p-R_B >= -1 in this interval.
                        slack = Fraction(10*h,LOW)+Fraction(1,10**13)
                        lo2 = first_less_than(h,U,sign,lo,stop,high+slack)
                        stop2 = first_less_than(h,U,sign,lo2,stop,low-slack)
                        for J in range(lo2,stop2):
                            counts["final_trials"] += 1
                            d, c = J-h, J+h
                            s = 2*U+sign*d
                            low2, high2 = log_bounds(s,c)
                            difference = ratio_difference(h,J,U,sign)
                            tol = Fraction(d*d,s*s)+Fraction(4*h*J,c*c)+Fraction(1,10**13)
                            if low2-tol <= difference <= high2+tol:
                                survivors.append([a,h,J,U,sign])
                value *= a
    return dict(counts=dict(counts), survivors=survivors)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--write", type=Path)
    parser.add_argument("--check", type=Path)
    args = parser.parse_args()
    bases = json.loads((HERE/"heights-above-24.json").read_bytes())
    assert max(cap for _,cap in bases) == 53
    result = verify(bases)
    if args.write:
        args.write.write_text(json.dumps(result,indent=2)+"\n",encoding="utf8")
    if args.check:
        assert result == json.loads(args.check.read_bytes())
    print(result)
