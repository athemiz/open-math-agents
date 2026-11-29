"""Eliminate the sole large primitive shape with at most four primes <=53."""

from argparse import ArgumentParser
from decimal import Decimal, localcontext
from fractions import Fraction
from math import factorial
from pathlib import Path
import json
import subprocess

from oddscale import exponential_bounds


SUPPORT = (3, 5, 7, 31)
VALUE = 244125
FLOOR = 36200000000000


def log_bounds(value):
    # Decimal proposes endpoints. Rational Taylor bounds verify each sign.
    scale = 10**9
    proposal = int(Decimal(value).ln()*scale)
    lower, upper = Fraction(proposal-1,scale), Fraction(proposal+2,scale)
    assert exponential_bounds(lower, 160)[1] < value < exponential_bounds(upper, 160)[0]
    return lower, upper


def integral_polynomial(w):
    return sum(Fraction(factorial(j),2**j*w**(j+1)) for j in range(12))


def integral_remainder(w):
    return Fraction(2*factorial(12),2**12*w**13)


def smooth_scales(maximum, offset=0, seed=1):
    if offset == len(SUPPORT):
        yield seed
        return
    while seed <= maximum:
        yield from smooth_scales(maximum, offset+1, seed)
        seed *= SUPPORT[offset]


def windows():
    # For z=T(B)/P(B), known explicit bounds give z+.50 < log(B) < z+.52.
    # Here z=(K^2-g^(-2))/(8V). Choosing g>=1 makes the following
    # enclosure uniform. Decimal.exp is correctly rounded, and we enlarge its
    # endpoints by one unit before taking integer parts.
    result = []
    with localcontext() as c:
        c.prec = 60
        for K in (7813, 7937):
            low = (Decimal(K*K-1)/(8*VALUE) + Decimal(".50")).exp()
            high = (Decimal(K*K)/(8*VALUE) + Decimal(".52")).exp()
            assert high < Decimal("1e30")
            lo, hi = int(low)-1, int(high)+2
            u = Fraction(K*K-1,8*VALUE)+Fraction(1,2)
            v = Fraction(K*K,8*VALUE)+Fraction(13,25)
            assert lo < exponential_bounds(u,160)[0] and exponential_bounds(v,160)[1] < hi
            result.append((K,lo,hi))
    return result


def theta_mass_band(B):
    """Enclose 2P(B)/B² using Table 8 of Broadbent et al. on three intervals."""
    a,b,d = 500000000,73000000000,10700000000000
    assert d <= B < 172000000000000 < 2**48
    intervals = ((a,b,20,Fraction(43,10**6),22000,790,Fraction(22,100000)),
                 (b,d,25,Fraction(351,10**8),270000,4170,Fraction(13,10**6)),
                 (d,B,30,Fraction(288,10**9),3270000,22000,Fraction(87,10**8)))
    # The normalized cutoff and truncated exponential-moment tails.
    error = Fraction(4*a*a,B*B)+Fraction(2,B)
    for lo,hi,w,psi,root,cube,epsilon in intervals:
        assert log_bounds(lo)[0]>w and log_bounds(hi)[1]<35
        assert root*root<=lo and cube**3<=lo
        assert psi + Fraction(7,5)*(Fraction(1,root)+Fraction(48,cube*cube)) < epsilon
        error += 4*epsilon*hi*hi/(w*B*B)
    wl,wh = log_bounds(B)
    return integral_polynomial(wh)-error, integral_polynomial(wl)+integral_remainder(wl)+error


def solve(primesum):
    rows = []
    for K, lower, upper in windows():
        tested = []
        for g in sorted(smooth_scales((2*upper+1)//K)):
            B = (K*g-1)//2
            if B <= FLOOR or B < lower:
                continue
            assert B <= upper and 2*B+1 == K*g
            target = VALUE*g*g
            row = {"g":g, "B":B, "required":target}
            loglo, loghi = log_bounds(B)
            def polynomial(u, last):
                return u + u**2/2 + u**3/2 + last*u**4
            mass = Fraction(2*target,B*B)
            if mass <= polynomial(1/loghi,Fraction(3,10)):
                row["analytic"] = "below"
            elif mass >= polynomial(1/loglo,Fraction(53,40)):
                row["analytic"] = "above"
            else:
                lo,hi = theta_mass_band(B)
                if mass < lo:
                    row["analytic"] = "below theta bound"
                elif mass > hi:
                    row["analytic"] = "above theta bound"
                else:
                    raise ValueError(("overlap with analytic enclosure",B))
            if primesum:
                masses = [int(subprocess.check_output([str(primesum), str(B), flag, "-t1"]))
                          for flag in ("--lmo","--deleglise_rivat")]
                assert masses[0] == masses[1] != target
                row["actual"] = masses[0]
            tested.append(row)
        rows.append({"K":K,"B_window":[lower,upper],"tested":tested})
    return rows


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--primesum", type=Path)
    cli.add_argument("--out", type=Path)
    args = cli.parse_args()
    data = solve(args.primesum.resolve() if args.primesum else None)
    encoded = json.dumps(data,indent=2)+"\n"
    if args.out:
        args.out.write_text(encoded,encoding="ascii")
    print(encoded)
