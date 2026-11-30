#!/usr/bin/env python3
"""Check local witnesses for the norm of the product at the terminal prime."""

import argparse
import json
from math import gcd, isqrt, prod
from pathlib import Path
from subprocess import run


WORK = Path(__file__).resolve().parents[2]

DIAGONAL = {
    4: 17, 414: 13, 423: 5, 142511: 5, 164637: 561199, 4031808: 5,
    4878612: 3, 14793444: 37, 83961758: 5, 77569266495: 37,
    310800308114: 7, 499848655087: 37,
}
LOWER = {
    34: 13, 160: 3, 989: 5, 1575: 7, 2923: 61, 30808: 3, 41653: 5,
    472830: 4703, 1877617: 3, 2432340: 3, 11504355: 381991, 41577291: 29,
    58350828: 11, 87388600: 3, 304770375: 155005351, 419791181: 17,
    663430730: 67, 17009850813: 5, 19124668901030: 41,
}
UPPER = {
    6: 41, 564: 11, 3115: 5, 343101: 20107, 176637805: 3,
    1123993716: 3, 9284694604: 7, 706985480161: 1031, 1673744414056: 5,
}

BAD_PLACE_WITNESSES = {
    2: 1, 3: 7, 5: 39, 19: 0, 31: 0, 53: 2, 67: 84, 107: 3,
    151: 22, 587: 1, 1009: 2, 1039: 4, 1109: 1377, 1861: 6, 1949: 3,
    8387: 3470, 27449: 93934, 208891: 98750, 213223: 2,
}


def triangle(n):
    return n * (n + 1) // 2


def is_odd_prime(n):
    return n >= 3 and n % 2 == 1 and all(n % d for d in range(3, isqrt(n) + 1, 2))


def local_unit(n, ell):
    assert n != 0
    exponent = 0
    while n % ell == 0:
        exponent += 1
        n //= ell
    return exponent, n % ell


def legendre(a, ell):
    symbol = pow(a % ell, (ell - 1) // 2, ell)
    assert symbol in (0, 1, ell - 1)
    return -1 if symbol == ell - 1 else symbol


def jacobi(a, n):
    sign = 1
    a %= n
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                sign = -sign
        if a % 4 == n % 4 == 3:
            sign = -sign
        a, n = n % a, a
    return sign if n == 1 else 0


def hilbert(a, b, ell):
    i, u = local_unit(a, ell)
    j, v = local_unit(b, ell)
    return legendre((-1 if i * j % 2 else 1) * pow(u, j, ell) * pow(v, i, ell), ell)


def conic(r, s, t, coefficient, norm):
    return r * r - coefficient * s * s == norm * t * t


def load(name):
    return json.loads((WORK / name).read_bytes())["rows"]


def diagonal_rows():
    for row in load("auditoria_normas_a154587.json"):
        B, p, S, U = (row[k] for k in ("B", "p", "Y", "U"))
        assert S == triangle(B) - U
        yield B, p, S, U


def lower_rows():
    for row in load("conjectura-nov29/niveis-do-deficit/catalogo/catalog.json"):
        B, p, t, S, U, before = (
            int(row[k]) for k in ("B", "p", "t", "P_p", "P_B", "preceding_prime_sum")
        )
        assert triangle(t) == triangle(B) - U == S - int(row["E"])
        assert before == S - p and before < triangle(t) <= S
        yield B, p, S, U


def upper_rows():
    for row in load("upper-level-audit/results.json"):
        B, p, t = (row[k] for k in ("canonical_lower_cutoff", "p", "t"))
        before, S = row["jump"]
        excess = row["lower_excess_at_endpoint"]
        U = triangle(B) - S - excess
        assert before == S - p and S == triangle(t) and 0 <= excess < B
        yield B, p, S, U


def check_independence(B, p, S, U, A, D, M):
    # Explicit rational points on each separate predecessor conic.
    assert (B, p, S, U) == (83961758, 357198967, 3325997869054417, 198790576151744)
    assert conic(-3045254562641, 13435, -39554439, A, 8 * p)
    assert conic(2 * B + 1, 1, 1, D, 8 * p)
    assert legendre(A, p) == legendre(D, p) == 1
    assert (B % 25, p % 25, U % 25) == (8, 17, 19)
    assert local_unit(A * D, 5) == (0, 3) and local_unit(M, 5) == (1, 3)
    assert hilbert(A, 8 * p, 5) == hilbert(D, 8 * p, 5) == 1


def verify(rows, witnesses):
    seen = set()
    for B, p, S, U in rows:
        X, V = 8 * S + 1, 8 * (S + U) + 1
        A, D, M = X - 8 * p, V - 8 * p, X + V - 8 * p
        assert A > 0 and D > 0 and M > 0 and X * V == A * D + 8 * p * M
        if B == 9:
            assert (p, S, U, A, D, M) == (11, 28, 17, 137, 273, 498)
            assert conic(285, 1, 1, A * D, 8 * p * M)
        else:
            ell = witnesses[B]
            assert is_odd_prime(ell) and hilbert(A * D, 8 * p * M, ell) == -1
            if B == 83961758:
                check_independence(B, p, S, U, A, D, M)
        seen.add(B)
    assert seen == witnesses.keys() | {9}
    return len(seen) - 1


def verify_jacobi_conditions():
    exclusions = []
    for B, p, S, U in diagonal_rows():
        X, V = 8 * S + 1, 8 * (S + U) + 1
        D = V - 8 * p
        midpoint = (X + D) // 2
        symbol = jacobi(U - p, X)
        assert symbol == jacobi(X, D) == jacobi(X, midpoint)
        if symbol == -1 and gcd(D, p * U) == gcd(midpoint, p * V) == 1:
            exclusions.append(B)
    assert exclusions == [164637, 4031808, 77569266495, 499848655087]
    print(f"Paired witnesses exist without factoring at B={exclusions}.")


def local_square_ratio(numerator, denominator, ell):
    if ell == 2:
        e = (abs(numerator) & -abs(numerator)).bit_length() - 1
        assert denominator % 2 == 1
        return e % 2 == 0 and (numerator >> e) % 8 == denominator % 8
    e, a = local_unit(numerator, ell)
    f, b = local_unit(denominator, ell)
    return (e - f) % 2 == 0 and legendre(a * b, ell) == 1


def verify_marked_cover(gp):
    B, p, v1, v2 = 423, 983, 887, 953
    primes = [2] + [q for q in range(3, p + 1, 2) if is_odd_prime(q)]
    for cutoff, c in ((7, -43824), (13, 71760)):
        prefix = sum(q for q in primes if q <= cutoff)
        assert 285**2 + c == (8 * prefix + 1) * (8 * (prefix + 17) + 1)
    S, U, W1, W2 = (sum(q for q in primes if q <= n) for n in (p, B, v1, v2))
    assert v1 in primes and v2 in primes and p in primes and B < v1 < v2 < p
    assert (S, U, W1, W2) == (74139, 15537, 62797, 70241) and S + U == triangle(B)
    X, V = 8 * S + 1, 8 * (S + U) + 1
    F1, F2 = ((8 * W + 1) * (8 * (W + U) + 1) for W in (W1, W2))
    c1, c2 = F1 - X * V, F2 - X * V
    assert (F1, F2, c1, c2) == (314826101721, 385609728025, -110678502496, -39894876192)

    factorization = {
        F1: {3: 2, 151: 1, 1109: 1, 208891: 1},
        F2: {5: 2, 67: 1, 8387: 1, 27449: 1},
        -c1: {2: 5, 53: 1, 107: 1, 587: 1, 1039: 1},
        -c2: {2: 5, 3: 1, 1949: 1, 213223: 1},
        c2 - c1: {2: 6, 19: 1, 31: 1, 1009: 1, 1861: 1},
    }
    for value, factors in factorization.items():
        assert value == prod(q ** e for q, e in factors.items())
    assert set(BAD_PLACE_WITNESSES) == set().union(*factorization.values())
    for ell, r in BAD_PLACE_WITNESSES.items():
        assert ell == 2 or is_odd_prime(ell)
        assert local_square_ratio(r * r + c1, F1, ell)
        assert local_square_ratio(r * r + c2, F2, ell)
    assert 10**12 + min(c1, c2) > 0

    d = prod(q for factors in (factorization[F1], factorization[F2])
             for q, e in factors.items() if e % 2)
    assert d == 539555588710247975249 and F1 * F2 == 15**2 * d
    a, b = d * c1, d * c2
    # The only 2-torsion point with all Kummer signs positive has abscissa -a.
    # Its first coordinate has odd 2-adic valuation, unlike the marked class d.
    assert a < b < 0 and -a % 64 == 32 and d % 2 == 1 and isqrt(d)**2 < d
    assert isqrt(F1)**2 < F1 and isqrt(F2)**2 < F2
    if gp:
        model = f"ellinit([0,{a+b},0,{a*b},0])"
        result = run([str(gp.resolve()), "-q", "-f"], input=f"print(ellrank({model}));\nquit\n",
                     text=True, capture_output=True, check=True)
        assert not result.stderr, result.stderr
        assert json.loads(result.stdout) == [0, 0, 2, []]
        print("PARI verified rank zero and the marked locally soluble class is not in Mordell–Weil.")
    else:
        print("Verified 19 local witnesses for the marked cover. Use --gp to verify its rank bound.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--gp", type=Path, help="PARI/GP executable for the rank certificate")
    args = parser.parse_args()
    for label, rows, witnesses in (
        ("diagonals", diagonal_rows(), DIAGONAL),
        ("lower crossings", lower_rows(), LOWER),
        ("upper crossings", upper_rows(), UPPER),
    ):
        count = verify(rows, witnesses)
        print(f"Verified {count} exclusions in {label} and the exact point at 28.")
    print("Both individual conics have rational points in the diagonal B=83961758.")
    verify_jacobi_conditions()
    verify_marked_cover(args.gp)


if __name__ == "__main__":
    main()
