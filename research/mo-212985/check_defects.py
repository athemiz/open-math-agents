"""Eliminate individual integer defects in the primitive direction with d=1."""
from decimal import Decimal as D
from fractions import Fraction as F
from math import factorial, isqrt
import json
from check_normalized import add, analytic, mul, positive, scale
from reduced_counts import bounds


QPLUS = [1, -F(1,2), -F(3,8), 2]
QMINUS = [1, -F(1,2), -F(3,8), -2]
LOW_SUM = [0,1,F(1,2),F(1,2),F(3,10)]
HIGH_SUM = [0,1,F(1,2),F(1,2),F(53,40)]
LOW_PI = [0,1,1,2,6]
HIGH_PI = [0,1,1,2,6,133]
MPLUS = add(add(QPLUS,[-1]),HIGH_PI)
MMINUS = add(add(QMINUS,[-1]),LOW_PI)
START = 100000


def global_checks():
    # qplus >= alpha; the endpoint correction is at most u^6.
    positive(add(add(mul(QPLUS,QPLUS),LOW_SUM),[-1,0,0,0,0,0,-1]),START)
    positive(QPLUS,START)
    # k^2/t^2 >= v+1.5v^2.
    positive(add(mul(LOW_PI,LOW_PI),scale(mul(HIGH_SUM,[0,1,F(3,2)]),-1)),29)
    # 2x-5 < h < 2x for d=1, by the two bounds on M.
    positive(add(scale(MMINUS,2),scale(mul([0,1],QMINUS),-1)),START)
    positive(add(mul([0,1],QPLUS),scale(mul([2,-5],MPLUS),-1)),START)


def upper(x0, x1, target):
    # Exclude E >= target on [x0,x1] by verifying E < target there.
    # Decimal only suggests c; the exact rational tests below certify it.
    log = D(x1).ln()
    c = F(log/2 + (1+log)/x1)
    assert sum((2*c)**i/factorial(i) for i in range(81)) > (1+F(2,x0**6))*(x1+c)
    positive(add(QPLUS,scale(MPLUS,-(1+target))),x0)
    z = [1,c]
    a = add(scale(mul(MPLUS,QPLUS),2),scale(mul(MPLUS,MPLUS),-(1+target)))
    b = add(mul([0,1],z),[0,0,F(3,2)])
    positive(add(mul(QPLUS,QPLUS,b),scale(mul(a,z,z),-1)),x0)


def candidate(h, r, lo, hi):
    pending = [(lo,hi)]
    leaves = 0
    while pending:
        lo,hi = pending.pop()
        result = bounds(lo,hi,1)
        if result == () or (result is not None and
                not (result[0] <= h <= result[1] and result[2] <= r <= result[3])):
            leaves += 1
            continue
        if hi-lo <= D("1e-11"):
            raise ArithmeticError(f"unresolved direction at {(lo,hi,h,r)}")
        mid = (lo+hi)/2
        pending.extend([(lo,mid),(mid,hi)])
    return leaves


def eliminate(e):
    center = int((D(e)/2).exp())
    margin = 10*(e+1)**2
    lo,hi = max(START,center-margin),center+margin+1
    if lo > START:
        outer = max(START,lo//2)
        if outer > START:
            upper(START,outer,F(e))
        upper(outer,lo,F(e))
    # y-x >= c on x>=hi. analytic independently certifies c and the sign.
    c = F(D(hi).ln()/2 - D(2)/hi)
    analytic(hi,c,F(e))
    tried = leaves = 0
    for r in range(isqrt(4*lo-11-e),isqrt(4*hi-1-e)+1):
        twice_h = r*r+1+e
        if twice_h % 2:
            continue
        h = twice_h//2
        if h % 2 == 0 and (h//2+r)%2 == 0:
            continue
        a = max(D(lo), D(h)/2)
        b = min(D(hi), D(h+5)/2)
        if a <= b:
            tried += 1
            leaves += candidate(h,r,a,b)
    return dict(defect=e,log_lower=lo,log_upper=hi,directions=tried,leaves=leaves)


if __name__ == "__main__":
    global_checks()
    print(json.dumps([eliminate(e) for e in range(24,52)],indent=2))
