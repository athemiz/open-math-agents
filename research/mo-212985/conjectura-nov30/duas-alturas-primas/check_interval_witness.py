"""Check the constructive integer interval and prime-offset examples exactly."""

from functools import cache
import json
from math import isqrt
from pathlib import Path


def prime(n):
    return n > 1 and all(n % k for k in range(2, isqrt(n) + 1))


def valuation(n, q):
    power = 0
    while n % q == 0:
        power += 1
        n //= q
    return power


@cache
def first_prime(d):
    for q in range(3, isqrt(4 * d // 3) + 1, 4):
        if prime(q) and (d % q == 0 or pow(-d, (q - 1) // 2, q) == 1):
            return q
    raise AssertionError(f"no eligible prime for {d}")


def witness(d, s, B):
    X = d * s * s
    assert X % 8 == 1 and 0 < X < 4 * B * B
    q = first_prime(d)
    a = q ** valuation(s, q)
    M = a * q
    assert 3 * M * M <= 4 * X
    if d % q == 0:
        R = (B // M + 1) * M
        case = "ramified"
    else:
        constant = (s // a) ** 2 * d
        first = B // a + 1
        roots = [j for j in range(first, first + q) if (j*j + constant) % q == 0]
        assert len(roots) == 2
        if 2 * M <= 3 * B:
            roots = [roots[0], roots[0] + q]
            case = "same class"
        else:
            assert q >= 7 and 0 < sum(roots) < q*q
            case = "opposite classes"
        R = a * next(j for j in roots if (j*j + constant) % (q*q))
    assert B < R <= 4*B and valuation(R*R + X, q) == 2*valuation(s, q) + 1
    return case


def check_genuine_offsets():
    source = Path(__file__).resolve().parents[2] / "auditoria_normas_a154587.json"
    controls = json.loads(source.read_bytes())["rows"]
    assert len(controls) == 13
    nonsquares = [8*row["Y"]+1 for row in controls if row["Y"] != 28]
    assert prime(103307) and all(pow(X, 51653, 103307) == 103306 for X in nonsquares)
    # Independent Legendre evaluations certify independent rational square classes.
    basis = {}
    primes_used = []
    for q in range(3, 500, 2):
        if not prime(q) or any(X % q == 0 for X in nonsquares):
            continue
        vector = sum((pow(X, (q-1)//2, q) == q-1) << index
                     for index, X in enumerate(nonsquares))
        while vector:
            pivot = vector.bit_length() - 1
            if pivot not in basis:
                basis[pivot] = vector
                primes_used.append(q)
                break
            vector ^= basis[pivot]
        if len(basis) == len(nonsquares):
            break
    assert len(basis) == len(nonsquares)
    print("Independent square classes witnessed by primes", primes_used)
    for row in controls:
        B, p, Y = row["B"], row["p"], row["Y"]
        X = 8*Y + 1
        if p <= B:
            assert (B, p, Y) == (4, 3, 5) and 6**2 < X < 7**2
            continue
        if X == isqrt(X)**2:
            assert (B, p, Y) == (9, 11, 28) and X == 15**2
            continue
        R, q = next((R, q) for R in range(B+1, min(2*B, p)+1) if prime(R)
                    for q in range(3, 200, 4)
                    if prime(q) and valuation(R*R + X, q) % 2)
        assert (R*R + X) % (q*q) and R % q and pow(X, (q-1)//2, q) == q-1
        print(f"B={B} p={p} R={R} q={q} valuation={valuation(R*R + X, q)}")


def main():
    counts = {}
    for d in range(17, 20000, 8):
        if any(d % (k*k) == 0 for k in range(3, isqrt(d)+1, 2)):
            continue
        q = first_prime(d)
        for s in {1, 3, q, q*q, 3*q}:
            minimum = isqrt(d*s*s)//2 + 1
            for B in {minimum, minimum + 1, 2*minimum, 5*minimum}:
                case = witness(d, s, B)
                counts[case] = counts.get(case, 0) + 1
    assert len(counts) == 3
    print("Integer interval construction:", counts)
    check_genuine_offsets()


if __name__ == "__main__":
    main()
