"""Screen true lower hits for every reduced slope in a prescribed denominator range."""

import argparse
import json
import sys
from collections import Counter
from fractions import Fraction
from math import gcd, isqrt
from pathlib import Path


HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent/"inventario-classes"))
from axler_rows import bounds_on_sum, log_bounds, triangular

LOWER = 36_200_000_000_000


def classify(b, t, a, d):
    log_lo, log_hi = log_bounds(b)
    if log_hi <= Fraction(1000*a+1499*d, 1000*d):
        return None
    if log_lo >= Fraction(1000*a+1521*d, 1000*d):
        return None
    required = triangular(b)-triangular(t)
    low, high = bounds_on_sum(b)
    reason = "below" if required < low else "above" if required > high else "open"
    return dict(B=b, t=t, a=a, d=d, A=d*triangular(t)-a*required,
                required=required, P_min=low, P_max=high, status=reason)


def scan(d_max, limit, first=1):
    assert 1 <= first <= d_max <= 256 and 30 <= limit <= 256
    stats = Counter()
    rows = []
    for d in range(first, d_max+1):
        max_g = isqrt(9*d)
        for a in range(29*d+1, limit*d+1):
            if gcd(a, d) != 1:
                continue
            stats["reduced_fractions"] += 1
            D = a*(a+d)
            root = isqrt(D)
            if root*root == D:
                stats["rational_roots"] += 1
                continue
            # The analytic log window bounds the bit length of the unreduced
            # upper center. The extra bits allow rounding and the factor 2.
            stop_bits = (1000*a+1521*d)//(693*d)+5
            start_bits = (1000*a+1499*d)//(694*d)-max_g.bit_length()-2
            m, s = 0, a
            u0, u, v0, v = 0, 1, 1, 0
            sign = 1
            steps = 0
            while True:
                quotient = (root+m)//s
                u0, u = u, quotient*u+u0
                v0, v = v, quotient*v+v0
                m = quotient*s-m
                s = (D-m*m)//s
                steps += 1
                bits = u.bit_length()
                if bits >= stop_bits:
                    break
                if bits >= start_bits and s <= 9*d and u & v & 1:
                    for g in range(1, isqrt(9*d//s)+1, 2):
                        K = sign*s*g*g
                        if abs(K-d) > 8*d or (K-d) % 8:
                            continue
                        b = (g*u-1)//2
                        if b <= LOWER:
                            continue
                        nbits = b.bit_length()
                        if (nbits-1)*693*d >= 1000*a+1521*d or nbits*694*d <= 1000*a+1499*d:
                            continue
                        t = (g*v-1)//2
                        assert K == (a+d)*(2*t+1)**2-a*(2*b+1)**2
                        result = classify(b, t, a, d)
                        if result is not None:
                            rows.append(result)
                            stats[result["status"]] += 1
                sign = -sign
            stats["continued_fraction_terms"] += steps
    return dict(first_denominator=first, last_denominator=d_max, max_ratio=limit,
                lower_exclusive=LOWER, stats=dict(stats), rows=rows)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--denominators", type=int, default=128)
    parser.add_argument("--first", type=int, default=1)
    parser.add_argument("--max-ratio", type=int, default=232)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    result = scan(args.denominators, args.max_ratio, args.first)
    if args.out:
        args.out.write_text(json.dumps(result, indent=2)+"\n", encoding="utf-8")
    print(result["stats"])
    if any(row["status"] == "open" for row in result["rows"]):
        print([(r["B"], r["a"], r["d"]) for r in result["rows"] if r["status"] == "open"])
