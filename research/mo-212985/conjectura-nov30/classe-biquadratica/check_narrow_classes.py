"""Verify the archived local tests and the explicit quartic Frobenius obstruction."""

import json
from math import gcd, isqrt
from pathlib import Path


def is_prime(n):
    if n == 2:
        return True
    if n < 2 or n % 2 == 0:
        return False
    return all(n % d for d in range(3, isqrt(n) + 1, 2))


def legendre(value, prime):
    residue = pow(value % prime, (prime - 1) // 2, prime)
    assert residue in (0, 1, prime - 1)
    return -1 if residue == prime - 1 else residue


def data_from_row(row):
    B, t, p = (row[key] for key in ("B", "t", "p"))
    target, previous, lower_sum, upper_sum = (
        int(row[key])
        for key in ("target", "preceding_prime_sum", "P_B", "P_p")
    )
    assert target == t * (t + 1) // 2 == B * (B + 1) // 2 - lower_sum
    assert previous < target <= upper_sum == previous + p
    first = 8 * previous + 1
    return B, t, p, first, first + 8 * lower_sum


def check_local_catalog(rows):
    bad_first_factors = {
        1575: 17,
        30808: 431,
        419791181: 17,
        19124668901030: 24277932403,
    }
    passed = []
    for row in rows:
        B, _, p, first, second = data_from_row(row)
        assert is_prime(p)
        if legendre(first, p) != 1 or legendre(second, p) != 1:
            continue
        passed.append(B)
        if B != 9:
            factor = bad_first_factors[B]
            assert is_prime(factor) and first % factor == 0
            assert first % (factor * factor) != 0
            assert legendre(2 * p, factor) == -1
    assert passed == [9, *bad_first_factors]
    return passed


def check_quartic_witness(row):
    B, _, p, first, second = data_from_row(row)
    q, r = 1878752791159, 18993034013663
    b = q * r
    assert B == 19124668901030 and p == 106016100865679
    assert len({41, q, r, p}) == 4
    assert all(is_prime(ell) for ell in (41, q, r, p))
    assert second == 41 * b and gcd(first, second) == 1
    assert q % 8 == r % 8 == p % 8 == 7
    assert legendre(second, p) == 1
    assert all(legendre(2 * p, ell) == 1 for ell in (41, q, r))
    assert all(d % 8 == 1 and legendre(d, p) == 1 for d in (41, -q, -r))

    x, y = 471105902835029, 73568466281308
    assert x * x - 41 * y * y == b
    assert gcd(x, b) == gcd(y, b) == 1
    assert all(legendre(41, ell) == 1 for ell in (q, r))
    roots_mod_8 = {s % 8 for s in range(16) if s * s % 16 == 41 % 16}
    assert roots_mod_8 == {3, 5}
    assert b % 8 == 1 and all((x + y * s) % 8 == 1 for s in roots_mod_8)

    root = 43426783578248
    assert root * root % p == 41
    values = [(x + y * s) % p for s in (root, p - root)]
    assert values == [63605587971038, 30477410773588]
    assert all(legendre(value, p) == -1 for value in values)
    return values


def check_known_triple(row):
    B, t, p, first, second = data_from_row(row)
    x, y, J = 2 * t + 1, 2 * B + 1, t + B + 1
    assert (B, t, p, J, first, second) == (9, 7, 11, 17, 137, 273)
    assert x * x - first == y * y - second == 8 * p
    D = first * second
    trace = x * y + 8 * p
    assert trace == 2 * x * J - first and trace * trace - D == 32 * p * J * J
    for modulus, root in ((p, -x * y), (J, first)):
        assert (root * root - D) % modulus == (trace + root) % modulus == 0
        assert (trace - root) % modulus != 0
    assert (-x * y) % 4 == (-trace) % 4


def main():
    catalog = (
        Path(__file__).resolve().parents[2]
        / "conjectura-nov29" / "niveis-do-deficit" / "catalogo" / "catalog.json"
    )
    rows = json.loads(catalog.read_text(encoding="utf-8-sig"))["rows"]
    assert len(rows) == 20
    passed = check_local_catalog(rows)
    print("Both splitting tests at p:", *passed)
    print("Both complete local tests on the archived pair: B=9 only")
    values = check_quartic_witness(max(rows, key=lambda row: row["B"]))
    print("Second coordinate at the largest B: trivial genus, nonsquare residues", *values)
    check_known_triple(next(row for row in rows if row["B"] == 9))
    print("Known triple: norms and orientations verified")


if __name__ == "__main__":
    main()
