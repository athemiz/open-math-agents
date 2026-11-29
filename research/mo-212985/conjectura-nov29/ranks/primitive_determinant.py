"""Certify restrictions on the primitive rank determinant by exact interval arithmetic."""
from argparse import ArgumentParser
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from math import factorial, gcd
import json

from verify_primitive_unit import log_interval, mass, rounded


COUNT_LOWER=(100,100,200,585,2385,11925,71550,500850)
COUNT_UPPER=(100,100,200,615,2415,12075,72450,660100)


def verify_constants():
    log_lo,log_hi=log_interval(29,80)
    assert Q("3.366")<log_lo<log_hi<Q("3.37")
    assert Q(5,4)+Q(9,112)-log_lo/2 < -Q(35,100)
    assert (9+Q(3,10)*log_hi)/29 < Q(35,100)
    assert Q("0.189653")*Q("5.27") < 1
    assert Q(27,10)**31 > 10**6*31**4
    assert sum(Q(4**j,factorial(j)) for j in range(9)) > 50
    for degree, bounds in (
        (1, [tuple(Q(c,100) for c in values) for values in (COUNT_LOWER,COUNT_UPPER)]),
        (2, [(1,Q(1,2),Q(1,2),c) for c in (Q(3,10),Q(53,40))]),
    ):
        ideal=[Q(factorial(j),degree**j) for j in range(12)]
        for coeff in bounds:
            filled=list(coeff)+[0]*(12-len(coeff))
            assert filled[:3] == ideal[:3]
            assert sum(abs(filled[j]-ideal[j])/28**(j-3) for j in range(3,12)) < 2


def sign(m, k, det):
    rank = Q(m,k)
    excess = Q(det,k*k)
    n = rank*rank+excess
    lo, hi = log_interval(n, 2*m.bit_length()+96)
    f = excess+Q(1,4)+(excess+Q(1,2))**2/rank**2
    error = (9+Q(3,10)*hi)/n
    if f-hi/2 > error:
        return 1
    if f-lo/2 < -error:
        return -1
    return 0


def coarse(k, det):
    minimal = 527*k//100+1
    with localcontext() as ctx:
        ctx.prec = max(60,det//(2*k*k)+50)
        center = int(k*(Decimal(det)/Decimal(k*k)+Decimal("0.25")).exp())
    width = 2
    while True:
        first, last = max(minimal,center-width), max(minimal,center+width)
        if (first == minimal or sign(first,k,det) == 1) and sign(last,k,det) == -1:
            break
        width *= 2
    for m in range(first,last+1):
        n, rem = divmod(m*m+det,k)
        if rem or gcd(gcd(m,n),k) != 1 or n*8 <= 233*k or 15*n*k >= 16*m*m:
            continue
        if sign(m,k,det) == 0:
            yield m,n


def count(w, upper):
    # Axler, Propositions 3.6 and 3.11. Coefficients are scaled by 100.
    coeff = COUNT_UPPER if upper else COUNT_LOWER
    total = Q(0)
    for c in reversed(coeff):
        total = (total+c)/w
    return total/100


def envelopes(a,b,degree,sharp):
    if degree == 1:
        lower,upper=count(b,False),count(a,True)
    else:
        lower,upper=mass(b,Q(3,10)),mass(a,Q(53,40))
    if not sharp or a < 32:
        return lower,upper
    u=a-4
    table=[(28,Q("0.0000017")),(30,Q("0.00000060")),
           (46,Q("0.0000000071")),(48,Q("0.0000000029")),(60,Q("0.000000000012"))]
    eps=min(error for at,error in table if u>=at)
    c=Q("1.06") if degree==1 else Q("3.01")
    radius=(2/(50**degree*u**4)+Q(factorial(12),degree**12)/u**13+c*eps/u)
    def polynomial(w):
        value=Q(0)
        for j in reversed(range(12)):
            value=(value+Q(factorial(j),degree**j))/w
        return value
    return max(lower,polynomial(b)-radius),min(upper,polynomial(a)+radius)


def fine(m, n, k, depth=10, sharp=False):
    N = Q(n,k)
    z = N+Q(9,4)
    expected_lower = (1+1/(2*N))**2
    expected_upper = Q(2*n+k,2*m)**2
    lo, hi = z+1/(z+2/z), z+2/z
    # exp(L)>10^6 L^4 for L>=31 (positive exponential series).
    tiny = 1/(10**6*lo**4)
    def ruled_out(a,b):
        ml,mh=envelopes(a,b,2,sharp)
        cl,ch=envelopes(a,b,1,sharp)
        zl,zr = 1-mh,1-ml+2*tiny
        jl,jr = 1-ch,1-cl
        if not zl/jr**2 <= expected_lower <= zr/jl**2:
            return True
        l,h = a, Q(107,100)*b
        for _ in range(11):
            ql,qh=envelopes(l,h,2,sharp)
            bottom = zl/(qh+tiny)
            top = zr/ql
            new_l = rounded(a+log_interval(bottom,100)[0]/2,False)
            new_h = rounded(b+log_interval(top,100)[1]/2,True)
            l,h=max(l,new_l),min(h,new_h)
            if l>h:
                return True
        ql,qh=envelopes(l,h,2,sharp)
        il,ih=envelopes(l,h,1,sharp)
        lower = ql/ih**2
        upper = (qh+tiny)/il**2
        return not lower <= expected_upper <= upper
    def visit(a,b,left):
        if ruled_out(a,b):
            return True
        if left == 0:
            return False
        mid=(a+b)/2
        return visit(a,mid,left-1) and visit(mid,b,left-1)
    return visit(lo,hi,depth)


def run(k,maxdet):
    candidates = [(m,n,k,d) for d in range(1,maxdet+1) for m,n in coarse(k,d)]
    remaining = [row for row in candidates if not fine(*row[:3])]
    final=[row for row in remaining if not fine(*row[:3],depth=13,sharp=True)]
    return {"k":k,"K_through":maxdet,"coarse":len(candidates),"theta_tests":remaining,"remaining":final}


if __name__ == "__main__":
    p=ArgumentParser(description=__doc__)
    p.add_argument("--k",type=int,nargs="+",default=list(range(1,22,2)))
    p.add_argument("--through",type=int,default=512)
    args=p.parse_args()
    if not __debug__ or min(args.k)<1 or any(k%2==0 for k in args.k) or args.through < 1:
        p.error("Use positive odd numerators, a positive determinant limit and enabled assertions.")
    verify_constants()
    for k in args.k:
        result=run(k,args.through)
        print(json.dumps(result),flush=True)
        if result["remaining"]:
            raise SystemExit("An interval survived. This run does not certify the requested range.")
