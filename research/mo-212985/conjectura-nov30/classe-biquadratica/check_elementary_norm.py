#!/usr/bin/env python3
"""Verify the integer data for the elementary obstruction to norm 2p."""

import argparse
import json
from math import gcd, isqrt
from pathlib import Path
import subprocess


HERE = Path(__file__).resolve().parent
CATALOG = HERE.parents[1] / "conjectura-nov29/niveis-do-deficit/catalogo/catalog.json"
B = 19_124_668_901_030
P = 106_016_100_865_679
Q = 1_878_752_791_159
R = 18_993_034_013_663
LAMBDA = 10_767_482_009
X, Y, Z = 191_659_844_265_976_190_155, 2_736_621, 11_025_901_577_216


def prime(n):
    return n == 2 or (n > 2 and n % 2 and all(n % d for d in range(3, isqrt(n)+1, 2)))


def character(n, modulus):
    value = pow(n % modulus, (modulus-1)//2, modulus)
    assert value in (0, 1, modulus-1)
    return -1 if value == modulus-1 else value


def lift_root(root, radicand, modulus, prime_modulus):
    difference, remainder = divmod(radicand-root*root, modulus)
    assert remainder == 0
    adjustment = difference*pow(2*root, -1, prime_modulus) % prime_modulus
    lifted = root + adjustment*modulus
    assert (lifted*lifted-radicand) % (modulus*prime_modulus) == 0
    return lifted


def replay(primesum):
    rows = json.loads(CATALOG.read_text(encoding="utf-8-sig"))["rows"]
    row = max(rows, key=lambda value: value["B"])
    assert row["B"] == B and row["p"] == P
    previous, lower, upper = (int(row[key]) for key in ("preceding_prime_sum", "P_B", "P_p"))
    t = row["t"]
    target = t*(t+1)//2
    assert target == int(row["target"]) == B*(B+1)//2-lower
    assert previous < target <= upper == previous+P
    if primesum:
        for cutoff, expected in ((B, lower), (P-1, previous)):
            output = subprocess.check_output([str(primesum.resolve()), str(cutoff),
                                              "--deleglise_rivat", "--threads=2"], text=True)
            assert int(output.strip()) == expected

    b = Q*R
    delta = 41*b
    assert delta == 8*(previous+lower)+1
    assert len({2, 41, Q, R, P, LAMBDA}) == 6
    assert all(prime(ell) for ell in (41,Q,R,P,LAMBDA))
    assert delta % 8 == 1 and character(delta,P) == 1
    assert all(character(2*P,ell) == 1 for ell in (41,Q,R))
    assert (2*P) % 8 not in {(s*s-t*t) % 8 for s in range(8) for t in range(8)}

    assert Z == 2**10*LAMBDA and gcd(gcd(X,Y),Z) == 1 and gcd(LAMBDA,2*P*delta*X*Y) == 1
    assert X > 0 and X*X-delta*Y*Y == 2*P*Z*Z
    root = -X*pow(Y,-1,LAMBDA) % LAMBDA
    assert root*root % LAMBDA == delta % LAMBDA and (X-Y*root) % LAMBDA != 0
    root = lift_root(root,delta,LAMBDA,LAMBDA)
    root = lift_root(root,delta,LAMBDA**2,LAMBDA)
    assert (X+Y*root) % LAMBDA**2 == 0 and (X+Y*root) % LAMBDA**3 != 0

    residues = {str(n): n % 41 for n in (2,P,Q,R,LAMBDA)}
    assert all(character(n,41) == 1 for n in (2,P,Q,R,-b))
    assert character(LAMBDA,41) == -1

    first_factor = {1575:17, 30808:431, 419791181:17, B:24277932403}
    for entry in rows:
        if entry["B"] not in first_factor:
            continue
        ell = first_factor[entry["B"]]
        first = 8*int(entry["preceding_prime_sum"])+1
        assert prime(ell) and first % ell == 0 and first % ell**2 != 0
        assert character(2*entry["p"],ell) == -1

    print(json.dumps({"B":B,"p":P,"A2":delta,"lambda":LAMBDA,
                      "root_mod_lambda_cubed":root,"residues_mod_41":residues,
                      "ramified_local_norms":"verified", "prefix_sums_recomputed":bool(primesum)},
                     indent=2))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--primesum", type=Path)
    replay(parser.parse_args().primesum)
