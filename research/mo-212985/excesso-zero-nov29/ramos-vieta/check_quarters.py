"""Test all integral Vieta coefficients for the first six odd gcds."""

import argparse
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path

from check_branches import (SCALE, axler_polynomial, binet_logs, log_bounds,
                            recurrence_pair, refinements)


CUTOFF = 45_500_000_000_000
MAX_N = 1_000_000


def ceil_div(a, b):
    return -(-a // b)


def possible_models(max_n):
    gcd_logs = [(g, *log_bounds(g)) for g in range(1, 12, 2)]
    log2_lo, log2_hi = log_bounds(2)
    for anchor in range(122, max_n + 1, 32):
        anchor_lo, anchor_hi = log_bounds(anchor)
        for n in range(anchor, min(anchor + 32, max_n + 1)):
            d = n - anchor
            log_n_lo = anchor_lo + SCALE * d * (2*anchor-d) // (2*anchor**2)
            log_n_hi = anchor_hi + ceil_div(SCALE*d, anchor)
            lambda_lo = log_n_lo - ceil_div(3*SCALE, n*n)
            lambda_hi = log_n_hi
            L_lo = -log2_hi
            L_hi = -log2_lo + ceil_div(2*SCALE, n)
            z = (n+2)*SCALE//4
            lower = z + SCALE//2
            upper = z + ceil_div(13*SCALE, 25) + ceil_div(31*SCALE, CUTOFF)
            for g, g_lo, g_hi in gcd_logs:
                first = max(1, 1+(lower-g_hi-L_hi)//lambda_hi)
                last = (upper-g_lo-L_lo)//lambda_lo
                for m in range(first, last+1):
                    if n % 2 == 0 or m % 3 != 1:
                        yield n, g, m, g_lo, g_hi


def scan(max_n):
    count, refined = 0, 0
    digest = sha256()
    quartic = []
    for n, g, m, g_lo, g_hi in possible_models(max_n):
        count += 1
        l_lo, l_hi, L_lo, L_hi = binet_logs(n)
        shift = max(45, min(100, n // 4))
        delta = Fraction(1, 1 << shift)
        z = Fraction(n+2, 4)
        w0_lo = Fraction(g_lo + L_lo + m*l_lo, SCALE)
        w0_hi = Fraction(g_hi + L_hi + m*l_hi, SCALE)
        if w0_hi <= z+Fraction(1,2) or w0_lo >= z+Fraction(13,25)+31*delta:
            continue
        refined += 1
        digest.update(f"{n},{g},{m}\n".encode("ascii"))
        actual_lo, actual_hi = 1/(z+30*delta), (1+delta)/z
        axler_lo = axler_polynomial(1/w0_hi, Fraction(3,10))
        axler_hi = axler_polynomial(1/(w0_lo-delta), Fraction(53,40))
        if actual_hi <= axler_lo or actual_lo >= axler_hi:
            continue
        h0, J0 = recurrence_pair(n,m)
        h,J = g*h0,g*J0
        b,t = (J+h-1)//2,(J-h-1)//2
        u,y = h*J//2,t*(t+1)//2
        D = (g*g-1)//2
        assert h+J == 2*b+1 and J-h == 2*t+1
        assert b*(b+1)//2 == u+y and 4*y == (n-2)*u+D
        if b <= CUTOFF:
            reason, side = "catalog", 1
        else:
            reason, side, _ = refinements(b,u,*log_bounds(b))
        quartic.append(dict(n=n,g=g,m=m,b=b,t=t,mass=str(u),reason=reason,side=side))
    return dict(max_n=max_n, coarse_models=count, refined_models=refined,
                refined_sha256=digest.hexdigest(), quartic=quartic)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, default=MAX_N)
    parser.add_argument("--check", type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    result = scan(args.max_n)
    print(json.dumps(result))
    if args.check:
        assert result == json.loads(args.check.read_bytes())
    if args.output:
        args.output.write_text(json.dumps(result,indent=2)+"\n", encoding="utf8")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    main()
