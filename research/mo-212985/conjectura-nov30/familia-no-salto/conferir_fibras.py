"""Rebuild the 50 unconditional rank bounds from the archived prime sums."""

import argparse
from fractions import Fraction
import json
from math import isqrt
from pathlib import Path
import subprocess


HERE = Path(__file__).resolve().parent
RESEARCH = HERE.parents[1]


def triangle(t):
    return t * (t + 1) // 2


def trial_prime(n):
    return n >= 2 and all(n % j for j in range(2, isqrt(n) + 1))


def small_prime_sum(v):
    assert isinstance(v, int) and 2 <= v <= 100 and trial_prime(v)
    return sum(q for q in range(2, v + 1) if trial_prime(q))


def valuation_two(n):
    assert n
    return (abs(n) & -abs(n)).bit_length() - 1


def doubled(a, b, x, y):
    assert y and y*y == x*(x+a)*(x+b)
    return Fraction((x*x-a*b)**2, 4*y*y)


def positive_examples():
    assert 28 == triangle(7) == small_prime_sum(11) == triangle(9) - small_prime_sum(7)
    for shift in (8, 17):
        X = 8*28 + 1
        V = X + 8*shift
        H = isqrt(X*V)
        assert H*H == X*V
        for W in (2, 5, 10, 17, 41):
            m = 28-W
            A, C = X-8*m, V-8*m
            x2 = doubled(2*m*A, 2*m*C, 16*m*m, 8*m*m*H)
            assert x2 == Fraction((64*m*m-A*C)**2, 16*X*V)
            assert valuation_two(x2.denominator) == 4
    X, V = 3521, 4801
    assert 4111**2 < X*V < 4112**2
    x2 = doubled(262542, 1283982, -271472, 49543640)
    assert valuation_two(x2.denominator) == 4


def build_checks():
    controls = json.loads((HERE / "fibras.json").read_bytes())
    diagonals = json.loads((RESEARCH / "auditoria_normas_a154587.json").read_bytes())["rows"]
    lower = json.loads((RESEARCH / "conjectura-nov29/niveis-do-deficit/catalogo/catalog.json").read_bytes())["rows"]
    assert len(diagonals) == 13 and len(lower) == 20
    checks = []
    for family, rows in (("diag", diagonals), ("lower", lower), ("adjacent", lower)):
        by_cut = {row["B"]: row for row in rows}
        chosen = controls[family]
        assert len(chosen) == len(by_cut)-1
        assert {r["B"] for r in chosen} == by_cut.keys() - {9}
        for choice in chosen:
            B = choice["B"]
            row = by_cut[B]
            p = row["p"]
            if family == "diag":
                S, U = row["Y"], row["U"]
                assert S == triangle(B)-U
            else:
                S, U = int(row["P_p"]), int(row["P_B"])
                t, E = row["t"], row["E"]
                assert triangle(t) == triangle(B)-U == S-E
                assert int(row["preceding_prime_sum"]) == S-p and 0 < E < p
                if family == "adjacent":
                    U = t+1
                    x, y = 2*t+1, 2*t+3
                    n = x*y + 8*E
                    product = (8*S+1)*(8*(S+U)+1)
                    assert n*n < product == n*n + 32*E < (n+1)**2
            reference = choice["reference"]
            W = S-p if reference == "preceding" else small_prime_sum(reference)
            m = S-W
            assert m > 0
            a = 2*m*(8*W+1)
            b = 2*m*(8*(W+U)+1)
            assert 0 < a < b
            checks.append((family, B, a, b, choice["cassels"]))
    return checks


def verify_rank_bounds(executable, checks):
    lines = ["default(parisizemax,500000000);"]
    for j, (_, _, a, b, _) in enumerate(checks):
        lines.append(f"R=ellrank(ellinit([0,{a+b},0,{a*b},0]));print([{j},R[1],R[2],R[3]]);")
    result = subprocess.run(
        [executable, "-q", "-f"], input="\n".join(lines + ["quit", ""]),
        text=True, capture_output=True, check=True,
    )
    outputs = [json.loads(line) for line in result.stdout.splitlines() if line.strip()]
    expected = [[j, 0, 0, s] for j, (_, _, _, _, s) in enumerate(checks)]
    if outputs != expected:
        raise ValueError(f"Unexpected rank bounds, see GP diagnostics: {result.stderr}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("gp", nargs="?", default="gp", help="PARI/GP executable")
    args = parser.parse_args()
    positive_examples()
    checks = build_checks()
    verify_rank_bounds(args.gp, checks)
    print("Verified all 50 rank-zero fibers, both explicit sections at 28, and the positive-rank false fiber.")


if __name__ == "__main__":
    main()
