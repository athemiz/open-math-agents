"""Exclude primitive count differences d by rigorous intervals in log(b)."""
from argparse import ArgumentParser
from collections import Counter
from decimal import Decimal as D, ROUND_CEILING, ROUND_FLOOR, getcontext
import json
from math import gcd

getcontext().prec = 40


def down(x):
    return x.next_minus()


def up(x):
    return x.next_plus()


class Interval:
    def __init__(self, lo, hi=None):
        self.lo = D(lo)
        self.hi = D(hi) if hi is not None else self.lo
        if self.hi < self.lo:
            raise ValueError("empty interval")

    def __add__(self, other):
        return Interval(down(self.lo + other.lo), up(self.hi + other.hi))

    def __sub__(self, other):
        return Interval(down(self.lo - other.hi), up(self.hi - other.lo))

    def __mul__(self, other):
        if min(self.lo, other.lo) < 0:
            raise ValueError("positive-factor product required")
        return Interval(down(self.lo * other.lo), up(self.hi * other.hi))

    def __truediv__(self, other):
        if self.lo < 0 or other.lo <= 0:
            raise ValueError("positive quotient required")
        return Interval(down(self.lo / other.hi), up(self.hi / other.lo))

    def sqrt(self):
        return Interval(down(self.lo.sqrt()), up(self.hi.sqrt()))

    def log(self):
        return Interval(down(self.lo.ln()), up(self.hi.ln()))

    def intersection(self, other):
        return Interval(max(self.lo, other.lo), min(self.hi, other.hi))

    def integers(self):
        return (int(self.lo.to_integral_value(rounding=ROUND_CEILING)),
                int(self.hi.to_integral_value(rounding=ROUND_FLOOR)))


ONE, TWO, HALF = Interval(1), Interval(2), Interval("0.5")


def sum_ratio(x, johnston=False):
    # Axler (2019), Theorems 1.1 and 1.2, for 2 P(z)/z^2, x=log(z).
    u = ONE/x
    result = u*(ONE + u*(HALF + u*(HALF + u*Interval("0.3", "1.325"))))
    if 36 <= x.lo and x.hi <= 41:
        result = result.intersection(TWO*li_polynomial(TWO*x) + Interval("-1e-7","1e-7"))
    if johnston and 70 <= x.lo and x.hi <= 80:
        result = result.intersection(TWO*li_polynomial(TWO*x) + Interval("-2e-10","2e-10"))
    return result


def li_polynomial(x):
    # F_7(exp(x))/exp(x), the seven-term expansion of li(exp(x))/exp(x).
    u = ONE/x
    value = ONE
    for k in range(6, 0, -1):
        value = ONE + Interval(k)*u*value
    return u*value


def count_ratio(x, johnston=False):
    # Axler (2018), remark after Proposition 3; Axler (2024), Corollary 6.
    u = ONE/x
    fourth = Interval(6, (Interval(6) + Interval(133)*u).hi)
    result = u*(ONE + u*(ONE + u*(TWO + u*fourth)))
    if 36 <= x.lo and x.hi <= 41:
        result = result.intersection(li_polynomial(x) + Interval("-5e-8","5e-8"))
    if johnston and 70 <= x.lo and x.hi <= 80:
        result = result.intersection(li_polynomial(x) + Interval("-1e-10","1e-10"))
    return result


def bounds(lo, hi, d, *, fixed_h=None, johnston=False, refinement=None):
    x = Interval(lo, hi)
    err = ONE/x
    err = err*err
    err = err*err*err  # x^(-6) exceeds exp(-x) for x >= 29.
    tiny = Interval(0, err.hi)
    def sum_at(w):
        base = sum_ratio(w,johnston)
        return base.intersection(refinement(w,True)) if refinement else base
    def count_at(w):
        base = count_ratio(w,johnston)
        return base.intersection(refinement(w,False)) if refinement else base
    alpha = (ONE - sum_at(x) + tiny).sqrt()  # t/b
    fraction = alpha - (ONE-count_at(x))  # (t-j)/b
    if fraction.lo <= 0:
        return None
    h = Interval(d)*alpha/fraction
    hmin, hmax = h.integers()
    if fixed_h is not None:
        if not hmin <= fixed_h <= hmax:
            return ()
        hmin = hmax = fixed_h
    if hmin > hmax:
        return ()
    # At an integer solution h=t/g. Restrict it before evaluating r.
    h = Interval(hmin, hmax)
    y = Interval(lo, up(2*hi))
    relative = Interval(1, (ONE + tiny/alpha).hi)  # 1+1/t
    base = x + alpha.log() + HALF*Interval(0, relative.log().hi)
    for _ in range(4):
        negative_log = Interval(0)-sum_at(y).log()
        y = y.intersection(base + HALF*negative_log)
    r = h*count_at(y)*(relative/sum_at(y)).sqrt()
    rmin, rmax = r.integers()
    if rmin > rmax:
        return ()
    if hmin == hmax and rmin == rmax:
        if gcd(hmin, d, rmin) != 1:
            return ()
        # For even h, T(hg) == rg-1 (mod 2) first forces g odd.
        if hmin % 2 == 0 and (hmin//2 + rmin) % 2 == 0:
            return ()
    return hmin, hmax, rmin, rmax


def scan(start, end, d, tolerance, *, johnston=False):
    if not (29 <= start < end and d >= 1 and tolerance > 0):
        raise ValueError("require log endpoints >= 29, positive d and tolerance")
    pending = [(start, end)]
    counts = Counter()
    possible = []
    while pending:
        lo, hi = pending.pop()
        result = bounds(lo, hi, d, johnston=johnston)
        if result == ():
            counts["excluded"] += 1
        elif hi-lo <= tolerance:
            counts["unresolved"] += 1
            possible.append((str(lo), str(hi), result))
        else:
            counts["split"] += 1
            mid = (lo+hi)/2
            if not lo < mid < hi:
                raise ArithmeticError("precision exhausted")
            pending.extend([(mid,hi),(lo,mid)])
    return dict(start=str(start), end=str(end), d=d, counts=counts,
                unresolved=possible)


if __name__ == "__main__":
    ap = ArgumentParser()
    ap.add_argument("--start", type=D, default=D(29))
    ap.add_argument("--end", type=D, default=D(10000))
    ap.add_argument("--difference", type=int, default=1)
    ap.add_argument("--tolerance", type=D, default=D("0.01"))
    ap.add_argument("--johnston", action="store_true", help="use the additional bounds at log endpoints 70 to 80")
    args = ap.parse_args()
    print(json.dumps(scan(args.start, args.end, args.difference, args.tolerance, johnston=args.johnston), indent=2))
