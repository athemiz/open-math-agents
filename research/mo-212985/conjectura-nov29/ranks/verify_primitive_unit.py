"""Certify all integer possibilities with primitive excess one and K <= 512."""

from decimal import Decimal, localcontext
from fractions import Fraction as Q
from functools import lru_cache
import json


def ceil_div(a, b):
    return -(-a//b)


def unit_log(x, bits):
    """Outward fixed-point atanh series for 1 <= x <= 2."""
    assert 1 <= x <= 2
    scale = 1 << bits
    u = (x-1)/(x+1)
    low, high = int(scale*u), ceil_div(scale*u.numerator, u.denominator)
    square_low = low*low//scale
    square_high = ceil_div(high*high, scale)
    start = end = 0
    terms = bits//3 + 4
    for n in range(terms):
        start += 2*low//(2*n+1)
        end += ceil_div(2*high, 2*n+1)
        low = low*square_low//scale
        high = ceil_div(high*square_high, scale)
    assert 9*scale < 4*(2*terms+1)*3**(2*terms+1)
    return Q(start, scale), Q(end+1, scale)


@lru_cache(maxsize=None)
def log_two(bits):
    return unit_log(Q(2), bits)


def log_interval(value, bits):
    x = Q(value)
    assert x >= 1
    k = x.numerator.bit_length()-x.denominator.bit_length()
    if x < 1 << k:
        k -= 1
    lo, hi = unit_log(x/(1 << k), bits)
    a, b = log_two(bits)
    return lo+k*a, hi+k*b


def coarse_sign(k, m):
    """Return +1 if F>E, -1 if F<-E, or zero when the test is inconclusive."""
    n = m*m+k
    a, b = log_interval(n, 2*m.bit_length()+100)
    main = k+Q(1,4)+(k+Q(1,2))**2/(m*m)
    tolerance = (9+Q(3,10)*b)/n
    if main-b/2 > tolerance:
        return 1
    if main-a/2 < -tolerance:
        return -1
    return 0


def admissible(k):
    # The approximate exponential merely selects a starting range. Its endpoints
    # are certified using that F+E and F-E are both strictly decreasing.
    with localcontext() as ctx:
        ctx.prec = max(50, k//2+40)
        center = int((Decimal(k)+Decimal("0.25")).exp())
    width = 2
    while True:
        first, last = max(6, center-width), max(6, center+width)
        if (first == 6 or coarse_sign(k, first) == 1) and coarse_sign(k, last) == -1:
            return [m for m in range(first, last+1) if coarse_sign(k,m) == 0]
        width *= 2


def mass(w, c):
    h = 1/w
    return h+h*h/2+h**3/2+c*h**4


def count(w, c):
    h = 1/w
    return h+h*h+c*h**3


def rounded(x, up):
    # Prevent repeated interval substitution from growing denominators.
    scale = 1 << 92
    a = x.numerator*scale
    return Q(ceil_div(a,x.denominator) if up else a//x.denominator, scale)


def test_remaining(m, k):
    n = m*m+k
    expected_lower = (1+Q(1,2*n))**2
    expected_upper = (Q(2*n+1,2*m))**2
    z = n+Q(9,4)
    left, right = z+1/(z+2/z), z+2/z
    assert left > 80
    # e^-80 < 10^-30, so this allowance includes all endpoint corrections.
    tiny = Q(1,10**30)
    signs = set()
    comparisons = []
    for cell in range(128):
        a = left+(right-left)*cell/128
        b = left+(right-left)*(cell+1)/128
        z0, z1 = 1-mass(a,Q(53,40)), 1-mass(b,Q(3,10))+2*tiny
        j0, j1 = 1-count(a,Q(23,10)), 1-count(b,2)
        if not z0/j1**2 <= expected_lower <= z1/j0**2:
            continue
        lo, hi = a, Q(107,100)*b
        for _ in range(8):
            bottom = z0/(mass(lo,Q(53,40))+tiny)
            top = z1/mass(hi,Q(3,10))
            new_lo, new_hi = log_interval(bottom, 96)[0], log_interval(top, 96)[1]
            lo, hi = rounded(a+new_lo/2, False), rounded(b+new_hi/2, True)
        lower = mass(hi,Q(3,10))/count(lo,Q(23,10))**2
        upper = (mass(lo,Q(53,40))+tiny)/count(hi,2)**2
        if lower <= expected_upper <= upper:
            raise ArithmeticError(f"Surviving box for m={m}, n={n}")
        signs.add(1 if lower>expected_upper else -1)
        comparisons.append(min(abs(lower-expected_upper), abs(upper-expected_upper)))
    assert comparisons
    return {"m":m, "n":n, "K":k, "tested_boxes":len(comparisons),
            "signs":sorted(signs), "lower_margin_in_millionths":int(10**6*min(comparisons))}


def main():
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled.")
    survivors = [(m,k) for k in range(1,513) for m in admissible(k)]
    assert survivors == [(9,2), (10,2), (26,3)]
    results = [test_remaining(m,k) for m,k in survivors]
    print(json.dumps({"K_range":[1,512], "small_candidates":results, "matches":0}, indent=2))


if __name__ == "__main__":
    main()
