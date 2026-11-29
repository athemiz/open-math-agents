"""Certify the remaining log(b) intervals at denominator multipliers 5 and 6."""
from decimal import Decimal
import json
from math import factorial
from pathlib import Path

from reduced_counts import Interval, ONE, TWO, down, up


def log_index(ratio):
    base = ratio + Interval("1.5")
    coarse = Interval(base.lo, (ratio+Interval("1.52")).hi)
    inv = ONE/coarse
    square = inv*inv
    correction = inv/Interval(4) + Interval(-square.hi, (TWO*square).hi)
    return coarse.intersection(base+correction)


def multiplier_window(n, excess, log_limit=None):
    factor = ONE+Interval(excess)/Interval(n*n)
    last = Interval(2*n*n)*Interval(2*n).log()
    upper = min(last.hi, Decimal(log_limit)-Decimal("1.5")) if log_limit else last.hi
    pending = [(Decimal(27), upper)]
    kept = []
    while pending:
        lo, hi = pending.pop()
        s = Interval(lo, hi)
        # r+1 = factor*s*p/(p+1), where p>b>exp(s+1.5).
        r = s*factor-ONE+Interval("-1e-9",0)
        wb, wp = log_index(s), log_index(r)
        logarithm = (s*(ONE+r)/(ONE+s)).log()
        need = Interval(down(logarithm.lo/2),up(logarithm.hi/2)) + Interval(0,"1e-10")
        difference = wp-wb
        if difference.hi < need.lo or difference.lo > need.hi:
            continue
        if hi-lo < Decimal("0.00005"):
            kept.append(wb)
        else:
            mid = (lo+hi)/2
            pending.extend([(lo,mid),(mid,hi)])
    if not kept:
        return None
    return dict(n=n, excess=excess, intervals=len(kept),
                min_log_b=str(min(w.lo for w in kept)),
                max_log_b=str(max(w.hi for w in kept)))


def exp_interval(w):
    return Interval(down(w.lo.exp()), up(w.hi.exp()))


def prime_share_reciprocal(w, rh=False):
    """Enclose T(x)/P(x) at log(x)=w in the two residual windows."""
    inv = ONE/w
    series = ONE
    for i in range(15, 0, -1):
        series = ONE + (Interval(i)/TWO)*inv*series
    approx = inv*series
    if 55 <= w.lo and w.hi <= 59:
        error = (Interval(5)/Interval(36))*w/exp_interval(w/TWO) + Interval("1e-16")
    elif 28 <= w.lo and (w.hi <= 59 or rh):
        # Johnston in the finite range, Schoenfeld under RH elsewhere.
        # Split the integral for li(x^2) at sqrt(x) in the prime variable.
        power = ONE
        for _ in range(17):
            power = power*w
        x = exp_interval(w)
        error = ((Interval(5)/Interval(36))*w/exp_interval(w/TWO)
                 + Interval(2*10**8)/(x*x) + Interval(6)/x
                 + Interval(2*factorial(16))/power)
    elif 81 <= w.lo and w.hi <= 85:
        error = Interval("1.2e-13")
    elif Decimal(55) <= w.lo and w.hi <= 84:
        # Johnston, Corollary 3.3 and Theorem 4.1/Table 2. Each cutoff
        # lies inside the stated range with pi(x)-li(x) bounded by
        # a*sqrt(x)*log(x). Integrating contributes at most 5a/3.
        if w.hi <= Decimal("59.8"):
            coeff = Interval(5)/Interval(36)
        else:
            a = next(a for top,a in [(69,1),(74,10),(79,100),(84,1000)]
                     if w.hi <= top)
            coeff = Interval(10*a)/Interval(3)
        power = ONE
        for _ in range(17):
            power = power*w
        x = exp_interval(w)
        error = (coeff*w/exp_interval(w/TWO) + Interval(2*10**8)/(x*x)
                 + Interval(6)/x + Interval(2*factorial(16))/power)
        if 72 <= w.lo:
            error = Interval(min(error.hi,Decimal("1.25e-13")))
        elif 70 <= w.lo:
            error = Interval(min(error.hi,Decimal("3.5e-13")))
    else:
        raise ValueError("outside the certified log ranges")
    box = approx + Interval(-error.hi, error.hi)
    return (ONE+ONE/exp_interval(w))/box


def refine_window(coarse, rh=False):
    n, e = coarse["n"], coarse["excess"]
    factor = ONE+Interval(e)/Interval(n*n)
    j = (n*n+e)//2
    assert 2*j == n*n+e
    upper = Decimal(coarse["max_log_b"])
    tolerance = Decimal("1e-14") if rh else Decimal("1e-9")
    if upper < 54:
        tolerance = max(tolerance, upper**3 * (-upper/2).exp()/100)
    pending = [(Decimal(coarse["min_log_b"]), upper)]
    kept = []
    while pending:
        lo, hi = pending.pop()
        w = Interval(lo,hi)
        z = prime_share_reciprocal(w,rh)
        s = z-ONE
        # (p+1)^2 = F*s^2*b(b+1)/(1+s); p>b implies both corrections
        # to log p from the two +1 terms have magnitude at most 1/b.
        rounding = (ONE/exp_interval(w)).hi
        y = w+s.log()-(z/factor).log()/TWO + Interval(-rounding,rounding)
        actual = prime_share_reciprocal(y,rh)
        expected = factor*s/(ONE+ONE/exp_interval(y))
        if actual.hi < expected.lo or expected.hi < actual.lo:
            continue
        if hi-lo <= tolerance:
            kept.append((w,s))
            continue
        mid = (lo+hi)/2
        pending.extend(((lo,mid),(mid,hi)))
    if not kept:
        return None
    w = Interval(min(row[0].lo for row in kept), max(row[0].hi for row in kept))
    s = Interval(min(row[1].lo for row in kept), max(row[1].hi for row in kept))
    c = exp_interval(w)*( (ONE+ONE/exp_interval(w))/(Interval(2*j)*(ONE+s)) ).sqrt()
    # t/c and (t+1)/c bracket sqrt(2Js), separated by 1/c;
    # likewise b/c and (b+1)/c bracket sqrt(2J(s+1)).
    gap = (ONE/c).hi
    t = (Interval(2*j)*s).sqrt()+Interval(-gap,gap)
    b = (Interval(2*j)*(ONE+s)).sqrt()+Interval(-gap,gap)
    return w, s, c, t, b


if __name__ == "__main__":
    path = Path(__file__).with_name("cobertura.json")
    data = json.loads(path.read_text(encoding="utf-8-sig"))
    p = Interval(data["minimum_p"])
    assert (p/(p.log()-Interval("0.5"))).lo > 907873798360
    bound = (Interval("1.001")+Interval("0.52")*Interval(27).log())/Interval(27)
    assert bound.hi < Decimal("0.101")
    for n, excess in [(5,1),(6,2)]:
        coarse = multiplier_window(n, excess)
        print(json.dumps(coarse))
        boxes = refine_window(coarse)
        print(json.dumps({key:[str(box.lo),str(box.hi)] for key,box in
                          zip(("log_b","s","c","t_over_c","b_over_c"),boxes)}))
