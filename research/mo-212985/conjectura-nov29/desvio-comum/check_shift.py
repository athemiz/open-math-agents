"""Evaluate the two sides of the coupled cutoff identity on genuine overlaps."""

from decimal import Decimal as D, getcontext
import json
from pathlib import Path


getcontext().prec = 66
ONE_EIGHTH = D(1) / 8
LOG_FOUR = D(4).ln()


def integral(x):
    """I(x) = Ei(2 log x) - Ei(log 4), with cancellation of Euler's constant."""
    w = 2*x.ln()
    result = (w/LOG_FOUR).ln()
    hi, lo = D(1), D(1)
    for k in range(1, 600):
        hi *= w/k
        lo *= LOG_FOUR/k
        result += (hi-lo)/k
        if k > 2*w and hi < D("1e-67"):
            return result
    raise ArithmeticError("Series did not converge at this test cutoff.")


def shift(x, mass):
    s = D(0)
    for _ in range(12):
        z = s.exp()
        v = z*x
        f = (integral(v)+ONE_EIGHTH)/z**2-ONE_EIGHTH
        deriv = (v*v/v.ln()-2*(integral(v)+ONE_EIGHTH))/z**2
        s -= (f-mass)/deriv
        if abs(f-mass) < D("1e-50")*x*x:
            return s
    raise ArithmeticError("Scale root did not converge.")


def continuous_cut(x, guess):
    mass = integral(x)
    b = guess
    for _ in range(14):
        difference = b*(b+1)/2-integral(b)-mass
        b -= difference/(b+D("0.5")-b/b.ln())
        if abs(difference) < D("1e-50")*b*b:
            return b
    raise ArithmeticError("Continuous cutoff did not converge.")


def verify(p, b, upper, lower):
    sp, sb = shift(p,upper), shift(b,lower)
    z = sp.exp()
    upper_arg, lower_arg = z*p, z*b
    b0 = continuous_cut(upper_arg,b)
    excess = b*(b+1)/2-lower-upper
    assert excess == 0
    fb = (integral(lower_arg)+ONE_EIGHTH)/z**2-ONE_EIGHTH
    h = lower_arg*(lower_arg+1)/2-integral(lower_arg)-integral(upper_arg)
    right = z*z*(excess+lower-fb) + (z-z*z)*b/2 + (1-z*z)/4
    assert abs(right-h) < D("1e-48")*b*b
    assert abs(p/(2*upper+D("0.25")).sqrt() -
               upper_arg/(2*integral(upper_arg)+D("0.25")).sqrt()) < D("1e-48")
    difference = p/b-upper_arg/b0
    assert difference*h < 0
    return difference,sb-sp


def main():
    catalog = Path(__file__).resolve().parents[2] / "auditoria_normas_a154587.json"
    rows = json.loads(catalog.read_bytes())["rows"]
    selected = [r for r in rows if r["B"] >= 10_000_000]
    assert len(selected) == 5
    for r in selected:
        p,b,upper,lower = (D(r[k]) for k in ("p","B","Y","U"))
        displacement, shift_difference = verify(p,b,upper,lower)
        print(f"p={p}  Q(p)={displacement:.10E}  s(B)-s(p)={shift_difference:.10E}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    main()
