"""Replay the quartic witness at the largest archived genuine lower crossing."""

import json
from math import gcd, isqrt, prod
from pathlib import Path


def prime_by_trial(n):
    return n == 2 or (
        n > 2 and n % 2 != 0
        and all(n % d for d in range(3, isqrt(n) + 1, 2))
    )


def jacobi(a, n):
    assert n > 0 and n % 2 != 0
    a %= n
    sign = 1
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                sign = -sign
        if a % 4 == n % 4 == 3:
            sign = -sign
        a, n = n % a, a
    return sign if n == 1 else 0


def check_witness(data):
    row = max(data, key=lambda item: item["B"])
    B, t, p = row["B"], row["t"], row["p"]
    target, before, U = (int(row[key]) for key in ("target", "preceding_prime_sum", "P_B"))
    assert target == t*(t+1)//2 == B*(B+1)//2 - U
    assert before < target < before + p == int(row["P_p"])
    assert prime_by_trial(p) and p % 4 == 3

    z = 2*B+1
    A = 8*(before+U)+1
    assert 0 < z < p
    factors = (41, 1878752791159, 18993034013663)
    assert factors[0] % 4 == 1 and all(f % 4 == 3 for f in factors[1:])
    assert 1 < factors[0] < factors[1] < factors[2]
    assert prod(factors) == A and all(prime_by_trial(f) for f in factors)
    assert jacobi(A, p) == 1 and gcd(A, z) == 1
    assert all(jacobi(2*p, f) == 1 for f in factors)
    plus, minus = factors[0], prod(factors[1:])
    residue = pow(2*p, (plus-1)//4, plus)
    assert residue == 1
    assert jacobi(2, plus) == 1 and jacobi(minus, z) == -1
    assert jacobi(2, z) == jacobi(z, p) == -1
    assert z % plus == 2 and jacobi(z, plus) == 1
    assert jacobi(A, z) == -1 and jacobi(-8*p, z) == 1
    print("Factor primalities and local splitting verified")
    print("Quartic test: -1 != +1")
    print("Direct Jacobi test at the center also fails")


def check_known_overlap(data):
    row = next(item for item in data if item["B"] == 9)
    B, t, p = row["B"], row["t"], row["p"]
    before, U = (int(row[key]) for key in ("preceding_prime_sum", "P_B"))
    A1 = 8*before+1
    A2 = A1 + 8*U
    assert A1 == 137 and A2 == 3*7*13
    assert all(prime_by_trial(q) for q in (3, 7, 13, 137))
    D = A1*A2
    x, y, h, J = 2*t+1, 2*B+1, B-t, B+t+1
    minus, plus = x*y - 8*p, x*y + 8*p
    assert (minus**2-D)//4 == 8*p*h*h == 2**5*11
    assert (plus**2-D)//4 == 8*p*J*J == 2**3*11*17**2
    assert minus % 4 == plus % 4 == 1
    assert D % 8 == 1
    for trace, modulus, root in ((minus, 11, 1), (plus, 11, 1),
                                 (plus, 17, 1), (A1, 17, -1)):
        assert (root*root-D) % modulus == (trace+root) % modulus == 0
        assert (trace-root) % modulus != 0
    print("Ideal orientations at 28 verified")


def main():
    root = Path(__file__).resolve().parents[2]
    catalog = root / "conjectura-nov29" / "niveis-do-deficit" / "catalogo" / "catalog.json"
    data = json.loads(catalog.read_text(encoding="utf-8-sig"))["rows"]
    check_witness(data)
    check_known_overlap(data)


if __name__ == "__main__":
    main()
