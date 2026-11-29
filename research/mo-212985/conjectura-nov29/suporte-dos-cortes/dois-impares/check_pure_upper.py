"""Exclude large primitive directions with a pure upper part in the smaller odd base."""

from argparse import ArgumentParser
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction as F
import json
from math import isqrt
from pathlib import Path


HERE = Path(__file__).resolve().parent
J_MIN = 1 << 24


def first_true(left, right, predicate):
    """First integer in [left,right) satisfying an increasing predicate."""
    while left < right:
        middle = (left + right) // 2
        if predicate(middle):
            right = middle
        else:
            left = middle + 1
    return left


def interval(h, U, sign, maximum_bits):
    right = min(1 << maximum_bits, (U+1)//2)
    if right <= J_MIN:
        return range(0)
    def source(J):
        return 16*h*U*(U+sign*(J-h))
    start = first_true(J_MIN, right, lambda J: 10*source(J) <= J*J*(10*J+21*h*maximum_bits))
    stop = first_true(start, right, lambda J: source(J) <= J**3)
    return range(start, stop)


def log_interval(s, c):
    with localcontext() as ctx:
        ctx.prec = 70
        p = Decimal(s).ln()
        b = Decimal(c).ln()
        return F(p.next_minus())-F(b.next_plus()), F(p.next_plus())-F(b.next_minus())


def controls():
    for h in (1, 2):
        for J in (J_MIN+2, J_MIN+751):
            shift = J-h
            product = J**3//(16*h)
            D = (isqrt(shift**2 + 4*product)-shift)//2+1
            for U, sign in ((D,1), (D+shift,-1)):
                found = interval(h,U,sign,26)
                brute = []
                for value in range(J_MIN, J+1000):
                    mass = 16*h*U*(U+sign*(value-h))
                    if value**3 < mass and 10*mass <= value**2*(10*value+21*h*26):
                        brute.append(value)
                assert list(found) == brute and J in found


def check(config):
    counts = Counter()
    survivors = []
    for h in (1, 2):
        for a, bits in config[str(h)]:
            assert 3 <= a < 2**23 and 24 < bits <= 100
            power = a
            while h*power*power < 1 << (3*bits):
                for coefficient in (1, 2):
                    U = coefficient*power
                    if U <= 2*J_MIN or h*U*U >= 1 << (3*bits):
                        continue
                    for sign in (-1, 1):
                        counts["upper_choices"] += 1
                        for J in interval(h, U, sign, bits):
                            if (h == 1 and J % 4 != 2) or (h == 2 and J % 2 != 1):
                                continue
                            W = U + sign*(J-h)
                            if W % 4 == 0 or W <= 2*J or h*max(U,W)**2 >= J**3:
                                continue
                            counts["integer_shapes"] += 1
                            d, c, s = J-h, J+h, U+W
                            # Compare the reciprocal difference to a rough bracket for log(s/c).
                            rp_num, rb_num = s*s, c*c
                            rp_den, rb_den = d*d, 4*h*J
                            numerator = rp_num*rb_den-rb_num*rp_den
                            denominator = rp_den*rb_den
                            bits_ratio = (s//c).bit_length()-1
                            if 100*numerator < (69*bits_ratio-4)*denominator:
                                continue
                            if 100*numerator > (70*(bits_ratio+1)+4)*denominator:
                                continue
                            counts["log_trials"] += 1
                            low, high = log_interval(s, c)
                            difference = F(numerator,denominator)
                            error = 1/F(rp_num,rp_den) + 1/F(rb_num,rb_den) + F(1,10**13)
                            if low-error <= difference <= high+error:
                                survivors.append(dict(h=h, a=a, J=J, D=min(U,W), E=max(U,W)))
                power *= a
    return dict(J_min=J_MIN, counts=dict(counts), survivors=survivors)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--exceptions", type=Path, default=HERE / "height-exceptions.json")
    parser.add_argument("--write", type=Path)
    parser.add_argument("--check", type=Path)
    args = parser.parse_args()
    controls()
    report = check(json.loads(args.exceptions.read_bytes()))
    if args.write:
        args.write.write_text(json.dumps(report, indent=2)+"\n",encoding="utf8")
    if args.check:
        assert report == json.loads(args.check.read_bytes())
    print(report)
