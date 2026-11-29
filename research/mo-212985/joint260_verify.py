"""Verify the two-norm certificates with Python's standard library."""

import json
from math import isqrt
from pathlib import Path


HERE = Path(__file__).resolve().parent


def isprime(n):
    if n == 2:
        return True
    return n > 2 and n % 2 == 1 and all(n % q for q in range(3, isqrt(n) + 1, 2))


def prime_prefix(n):
    return sum(p for p in range(2, n + 1) if isprime(p))


def triangular(n):
    return n * (n + 1) // 2


def valuation(n, q):
    if n == 0:
        raise ValueError("the valuation of zero is not finite")
    e = 0
    while n % q == 0:
        n //= q
        e += 1
    return e, n


def legendre(n, q):
    symbol = pow(n, (q - 1) // 2, q)
    return -1 if symbol == q - 1 else symbol


def verify_overlap(row):
    Y, p, B, U = (row[key] for key in ("Y", "p", "B", "P_at_B"))
    assert isprime(p) and not isprime(B)
    assert triangular(B) - U == Y
    if Y == 28:
        assert (p, B) == (11, 9) and prime_prefix(B) == U and prime_prefix(p) == Y
        x, u, v = row["joint_solution"]
        assert 8 * (Y - p) + 1 == 137 and 8 * (Y - B) + 1 == 17 * 3**2
        assert x*x - 137*u*u == 8*p and x*x - 17*v*v == 8*B
        return
    q = row["q"]
    assert q > 2 and isprime(q)
    assert row["norm"] in ("prime", "nonprime")
    jump = p if row["norm"] == "prime" else B
    discriminant = 8 * (Y - jump) + 1
    if row["case"] == "ramified":
        assert valuation(discriminant, q)[0] == 1 and legendre(8 * jump, q) == -1
        assert row["obstruction_modulus"] == q
    else:
        assert row["case"] == "inert"
        exponent, _ = valuation(jump, q)
        assert exponent % 2 == 1 and legendre(discriminant, q) == -1
        assert row["obstruction_modulus"] == q ** (exponent + 1)


def verify_example(row):
    Y, p, B = (row[key] for key in ("Y", "p", "B"))
    C = triangular(B) - prime_prefix(B)
    assert isprime(p) and not isprime(B) and prime_prefix(p) == Y
    assert C - B < Y <= C and C - Y == row["excess"]
    modulus = row["modulus"]
    squares = {x*x % modulus for x in range(modulus)}
    for jump, d, a, witness, residues in (
        (p, row["dp"], row["a"], row["top_integral"], row["upper_squares"]),
        (B, row["dB"], row["b"], row["lower_integral"], row["lower_squares"]),
    ):
        assert d > 0 and a > 0 and d*a*a == 8*(Y - jump) + 1
        assert all(d % (k*k) for k in range(2, isqrt(d) + 1))
        x, y = witness
        assert x % 2 == y % 2 == 1 and x*x - d*y*y == 8*jump
        possible = squares & {(8*jump + d*s) % modulus for s in squares}
        assert possible and sorted(possible) == residues
    assert not set(row["upper_squares"]) & set(row["lower_squares"])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run the verifier with assertions enabled")
    rows = [json.loads(line) for line in (HERE / "joint260_overlap_witnesses.jsonl").read_text().splitlines()]
    assert len({row["Y"] for row in rows}) == len(rows) == 13
    assert sum(row["Y"] == 28 for row in rows) == 1
    for row in rows:
        verify_overlap(row)
    verify_example(json.loads((HERE / "joint260_integral_example.json").read_bytes()))
    print("Verified 12 individual obstructions, the joint solution at 28, and the integral mod-9 example.")
