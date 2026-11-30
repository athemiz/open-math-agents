"""Rebuild the three outside factors and test necessary conditions on genuine overlaps."""

import argparse
from fractions import Fraction
import json
from math import prod
from pathlib import Path
import subprocess


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def run_gp(executable, lines):
    result = subprocess.run([executable, "-q", "-f"], input="\n".join(lines + ["quit", ""]),
                            text=True, capture_output=True, check=True)
    if result.stderr.strip():
        raise ValueError(result.stderr)
    return [json.loads(line) for line in result.stdout.splitlines() if line.strip()]


def symbols(q, a):
    r = pow(a % q, (q-1)//2, q)
    return -1 if r == q-1 else r


def sextic(r):
    s = r*r
    return (2-s)*(2*s-1)*(9*s-8)


def curve_examples(gp):
    d = 73
    assert d % 24 == 1 and symbols(d, 10) == symbols(d, -7) == -1
    for a, b, x, y in (
        (7*d, 27*d, -1089, 23562),
        (-10*d, -24*d, Fraction(197192, 289), Fraction(28980944, 4913)),
    ):
        assert y and y*y == x*(x+a)*(x+b)
    assert run_gp(gp, [
        "for(i=1,2,E=if(i==1,ellinit([0,34*73,0,189*73^2,0]),ellinit([0,-34*73,0,240*73^2,0]));v=ellrank(E);print([v[1],v[2]]))"
    ]) == [[1, 1], [1, 1]]
    for p, r in ((5, 2), (11, 4), (13, 2)):
        assert symbols(p, sextic(1)) == 1 and symbols(p, sextic(r)) == -1
    assert all((3*x**4+136*x**3+1134*x*x-35721) % 11 for x in range(11))
    assert all((3*x**4-136*x**3+1440*x*x-57600) % 11 for x in range(11))
    r = Fraction(19, 15)
    h = Fraction(3*7, 15**3)
    assert sextic(r) == 145337 * h*h


def audit(gp):
    rows = json.loads((ROOT / "auditoria_normas_a154587.json").read_bytes())["rows"]
    commands, inputs = [], []
    for row in rows:
        S, U, B = row["Y"], row["U"], row["B"]
        X = 8*S+1
        assert S+U == B*(B+1)//2
        terms = [X-8*U, X+16*U, X+72*U]
        assert min(terms) > 0
        inputs.append((B, terms))
        for n in terms:
            commands.append(f"f=factor({n});print(vector(matsize(f)[1],i,[f[i,1],f[i,2],isprime(f[i,1])]))")
    all_factors = iter(run_gp(gp, commands))
    print("B | squarefree product | first inert prime of odd total valuation")
    for B, terms in inputs:
        mask = set()
        for n in terms:
            factors = next(all_factors)
            assert prod(q**e for q, e, _ in factors) == n
            assert len({v[0] for v in factors}) == len(factors)
            for q, e, primality in factors:
                assert e >= 1 and primality == 1
                if e % 2:
                    mask.symmetric_difference_update((q,))
        d = prod(mask)
        inert = sorted(q for q in mask if q % 8 in (3, 5))
        print(B, d, inert[:1])
        if B == 9:
            assert d == 145337 and not inert
        if B == 4:
            assert terms == [1, 121, 401] and d == 401
            assert symbols(401, 3) == -1
        if B > 9:
            assert {3, 5, 11, 13, 19}.intersection(inert)
    assert next(all_factors, None) is None


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("gp", nargs="?", default="gp")
    args = parser.parse_args()
    curve_examples(args.gp)
    audit(args.gp)
