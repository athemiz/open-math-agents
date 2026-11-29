"""Exact polynomial and interval bounds for (t^2-j^2-k^2)/(t-j)^2."""
from fractions import Fraction as F
from math import comb, factorial
from decimal import Decimal as D
from reduced_counts import (Interval, ONE, TWO, HALF, sum_ratio, count_ratio)

if not __debug__:
    raise RuntimeError("Run this verifier with Python assertions enabled.")


def add(a, b):
    c = [F(0)] * max(len(a), len(b))
    for poly in (a, b):
        for i, v in enumerate(poly):
            c[i] += v
    return c


def scale(a, c):
    return [c*v for v in a]


def mul(*args):
    acc = [F(1)]
    for a in args:
        out = [F(0)] * (len(a)+len(acc)-1)
        for i, v in enumerate(acc):
            for j, w in enumerate(a):
                out[i+j] += v*w
        acc = out
    return acc


def positive(a, x0):
    # Substitute u=z/[x0(1+z)] and clear (1+z)^degree.
    # Nonnegative coefficients, at least one positive, give strict positivity.
    n = len(a)-1
    vals = [sum(F(a[k], x0**k)*comb(n-k,i-k) for k in range(i+1))
            for i in range(n+1)]
    assert min(vals) >= 0 and vals[-1] > 0, (x0, vals)


def exp_upper(x):
    # After degree 80 the ratio after the first omitted term is at most x/82.
    assert 0 < x < 82
    return sum(x**i/factorial(i) for i in range(81)) + x**81/factorial(81)/(1-x/82)


def analytic(x0, c, target):
    unit = [F(1)]
    q = [1, -F(1,2), -F(3,8), -2]
    high_sum = [0, 1, F(1,2), F(1,2), F(53,40)]
    low_pi = [0, 1, 1, 2, 6]
    positive(add(add(unit,scale(high_sum,-1)),scale(mul(q,q),-1)), x0)
    # M = 1-j/t >= m/q.
    m = add(add(q,[-1]),low_pi)
    positive(m,x0)
    positive(q,x0)
    s0 = sum(F(v,x0**i) for i,v in enumerate(high_sum))
    assert exp_upper(2*c) < 1/s0-1
    high_pi = [0,1,1,2,6,133]
    assert sum(F(v,x0**i) for i,v in enumerate(high_pi)) < 1/(1+target)
    # Upper bound for (pi(p)/p)^2 / (2P(p)/p^2) in v=1/log(p).
    low_sum = [0, 1, F(1,2), F(1,2), F(3,10)]
    majorant = [0, 1, F(3,2), 7]
    positive(add(mul(low_sum,majorant),scale(mul(high_pi,high_pi),-1)),29)
    # v <= u/(1+c*u); clear q^2 (1+c*u)^3 in the target inequality.
    z = [1,c]
    a = add(scale(mul(m,q),2),scale(mul(m,m),-(1+target)))
    b = add(add(mul([0,1],z,z),mul([0,0,F(3,2)],z)),[0,0,0,7])
    correction = [1,0,0,0,0,0,2]
    positive(add(mul(a,z,z,z),scale(mul(q,q,b,correction),-1)),x0)


def small(lo, hi, target):
    x = Interval(lo,hi)
    u = ONE/x
    z = u*u
    tiny = Interval(0, (z*z*z).hi)
    alpha = (ONE-sum_ratio(x)+tiny).sqrt()
    M = ONE-(ONE-count_ratio(x))/alpha
    if M.lo <= 0:
        return False
    rel = Interval(1,(ONE+tiny/alpha).hi)
    base = x+alpha.log()+HALF*Interval(0,rel.log().hi)
    y = Interval(lo, 2*hi)
    for _ in range(4):
        y = y.intersection(base+HALF*(Interval(0)-sum_ratio(y).log()))
    ratio = count_ratio(y)
    k2 = ratio*ratio*rel/sum_ratio(y)
    return (TWO*M-(ONE+target)*M*M-k2).lo > 0


if __name__ == "__main__":
    analytic(100,F(2),F(23,4))
    analytic(100000,F(1151,200),F(23))
    pending = [(D(29),D(100))]
    closed = 0
    while pending:
        lo,hi = pending.pop()
        if small(lo,hi,Interval("5.75")):
            closed += 1
        else:
            assert hi-lo > D("1e-8")
            mid = (lo+hi)/2
            pending.extend([(lo,mid),(mid,hi)])
    print("Verified both polynomial bounds and",closed,"closed intervals on [29,100].")
