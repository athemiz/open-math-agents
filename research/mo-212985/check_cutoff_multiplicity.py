"""Check the modular rank, exact contact polynomials, and both center formulas."""

from functools import reduce
from itertools import product
from math import factorial, gcd, isqrt


def prime_above(d):
    return next(p for p in range(d + 1, 2 * d + 1) if all(p % i for i in range(2, isqrt(p) + 1)))


def multiply(a, b, last, modulus=None):
    out = [0] * (min(last, len(a) + len(b) - 2) + 1)
    for i, x in enumerate(a):
        if x:
            for j in range(min(len(b), len(out) - i)):
                out[i + j] += x * b[j]
    return [x % modulus for x in out] if modulus else out


def powers(a, d, last, modulus=None):
    result = [[1]]
    for _ in range(d):
        result.append(multiply(result[-1], a, last, modulus))
    return result


def columns(a, v, d, last, modulus=None):
    pa, pv = powers(a, d, last, modulus), powers(v, d, last, modulus)
    return [multiply(x, y, last, modulus) for x, y in product(pa, pv)]


def verify_modular_rank(d):
    ell = prime_above(d)
    a = [0] + [factorial(n - 1) % ell for n in range(1, ell + 1)]
    v = [0] + [a[n] * pow(2, 1 - n, ell) % ell for n in range(1, ell + 1)]
    assert a[-1] == v[-1] != 0 and a[-2] != v[-2]
    basis = {}
    for row in columns(a, v, d, 2 * ell * d, ell):
        while True:
            while row and row[-1] == 0:
                row.pop()
            assert row, "modular relation among the original monomials"
            pivot = len(row) - 1
            if pivot not in basis:
                factor = pow(row[-1], -1, ell)
                basis[pivot] = [x * factor % ell for x in row]
                break
            factor = row[-1]
            row = [(x - factor * y) % ell for x, y in zip(row, basis[pivot])]
    assert len(basis) == (d + 1) ** 2
    return ell, len(basis)


def primitive(vec):
    divisor = reduce(gcd, vec, 0)
    return [v // divisor for v in vec] if divisor else vec


def exact_contact(d):
    """Find a characteristic-zero witness, independently of the modular elimination."""
    last = 2 * d * prime_above(d)
    # A(2z) and V(2z) have integral coefficients and the same contact orders.
    a = [0] + [2 ** n * factorial(n - 1) for n in range(1, last + 1)]
    v = [0] + [2 * factorial(n - 1) for n in range(1, last + 1)]
    raw = [col + [0] * (last + 1 - len(col)) for col in columns(a, v, d, last)]
    k = len(raw) // 2
    basis = {}
    for column in range(k + 1):
        row = raw[column][:k] + [int(i == column) for i in range(k + 1)]
        for pivot, previous in sorted(basis.items()):
            if row[pivot]:
                x, y = previous[pivot], row[pivot]
                row = primitive([x * s - y * t for s, t in zip(row, previous)])
        pivot = next((i for i in range(k) if row[i]), None)
        if pivot is None:
            coeff = primitive(row[k:])
            assert any(coeff)
            valuation = next(n for n in range(last + 1) if sum(c * col[n] for c, col in zip(coeff, raw)))
            assert k <= valuation <= last <= 4 * d ** 2
            return valuation
        basis[pivot] = row
    raise AssertionError("missing rational kernel vector")


def verify_endpoints(limit):
    is_prime = bytearray(b"\x01") * (limit + 1)
    is_prime[:2] = b"\x00\x00"
    for p in range(2, isqrt(limit) + 1):
        if is_prime[p]:
            is_prime[p*p::p] = b"\x00" * ((limit - p*p) // p + 1)
    total = count = upper = lower = 0
    triangular_prime_sums = set()
    triangular_lower_sums = set()
    for n in range(1, limit + 1):
        if is_prime[n]:
            total += n
            count += 1
        target = total if is_prime[n] else n * (n + 1) // 2 - total
        root = isqrt(8 * target + 1)
        if root ** 2 != 8 * target + 1:
            continue
        center = 2 * n + 1
        g = gcd(center, root, count)
        q = center // g
        numerator = root ** 2 if is_prime[n] else center ** 2 - root ** 2
        assert q * 2 * count % center == 0 and q ** 2 * numerator % center ** 2 == 0
        assert abs(numerator * n ** 2 - 2 * total * center ** 2) <= 5 * n * center ** 2
        if is_prime[n]:
            upper += 1
            triangular_prime_sums.add(target)
        else:
            lower += 1
            triangular_lower_sums.add(target)
            norm = 8 * (target - total) + 1
            assert norm == 2 * root ** 2 - center ** 2 and norm % gcd(center, root) ** 2 == 0
    common = triangular_prime_sums & triangular_lower_sums
    assert common == {28}
    return upper, lower


if __name__ == "__main__":
    for d in range(2, 15):
        ell, rank = verify_modular_rank(d)
        print(f"d={d}, prime={ell}, independently computed modular rank={rank}")
    print("Characteristic-zero contact orders:", [exact_contact(d) for d in range(2, 6)])
    print("Upper and lower triangular endpoints through one million:", verify_endpoints(1_000_000))
