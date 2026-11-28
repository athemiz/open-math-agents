"""Check 108 integer examples for the quartic norm formulas.

Run with Python 3.8 or newer. The script requires only the standard library.
"""

from math import gcd, isqrt


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def valuation(n, prime):
    exponent = 0
    while n % prime == 0:
        exponent += 1
        n //= prime
    return exponent


def square_multiplier(n):
    if isqrt(n) ** 2 == n:
        return 1
    if n % 2 == 0 and isqrt(n // 2) ** 2 == n // 2:
        return 2
    raise AssertionError(f"{n} is neither a square nor twice a square")


def check_norm(v, u, z):
    norm = v**4 + 1
    a = v**2 + 1
    j_plus = u * a + 2 * z * v - norm
    j_minus = u * a - 2 * z * v - norm
    f_plus = gcd(norm, j_plus)
    f_minus = gcd(norm, j_minus)

    check(u**2 - 2 * z**2 == norm, "norm")
    check(j_plus > 0 and j_minus > 0, "positive factors")
    check(j_plus * j_minus == norm * (u - a) ** 2, "product identity")
    check(j_plus * (j_plus + 2 * norm) == 2 * (a * z + u * v) ** 2, "plus sign")
    check(j_minus * (j_minus + 2 * norm) == 2 * (a * z - u * v) ** 2, "minus sign")
    check(f_plus * f_minus == norm, "factorization of the norm")
    check(gcd(f_plus, f_minus) == gcd(u, z), "common divisor")
    check(
        square_multiplier(j_plus // f_plus) == square_multiplier(j_minus // f_minus),
        "common squarefree multiplier",
    )
    return j_plus, j_minus


def check_constructed_examples():
    tested = 0
    for k in range(3, 301, 3):
        m = k**2 + k + 1
        d = 2 * m**2 - 1
        a = (k + 1) ** 2 * pow(k**2, -1, d) % d
        v = m * (1 + a) % d
        v += d * (-v * pow(d, -1, 6) % 6)
        v += 6 * d * 1_000_000
        check(a**2 % d == d - 1 and v % 6 == 0, "congruence for v")

        quotient, remainder = divmod(v * v - 2 * m * v + 1, d)
        check(remainder == 0 and quotient > 0, "integer quotient")
        u, z = v * v + 1 + 2 * quotient, v + 2 * m * quotient
        x, y = u + z, u + 2 * z
        check(x % 2 == y % 2 == 1, "odd discriminant roots")
        t, b = (x - 1) // 2, (y - 1) // 2
        check(t < b and b > 3 and b % 3 == 0, "composite lower endpoint")
        triangular = t * (t + 1) // 2
        lower_sum = b * (b + 1) // 2 - triangular
        check(triangular - lower_sum == 2 * (v // 2) ** 4, "quartic difference")
        check_norm(v, u, z)
        tested += 1
    return tested


def check_imprimitive_examples():
    tested = 0
    for v in range(2, 1_000, 2):
        norm = v**4 + 1
        for prime in (17, 41, 73, 89, 97):
            reduced_norm, remainder = divmod(norm, prime**2)
            if remainder:
                continue
            for reduced_z in range(1, 100_001):
                square = reduced_norm + 2 * reduced_z**2
                reduced_u = isqrt(square)
                if reduced_u**2 == square:
                    break
            else:
                continue

            u, z = prime * reduced_u, prime * reduced_z
            j_plus, j_minus = check_norm(v, u, z)
            e = valuation(norm, prime)
            m = valuation(gcd(u, z), prime)
            check(m > 0, "nonprimitive example")
            check(
                sorted((valuation(j_plus, prime), valuation(j_minus, prime))) == [m, e - m],
                "valuation split",
            )
            tested += 1
    return tested


def main():
    constructed = check_constructed_examples()
    imprimitive = check_imprimitive_examples()
    check((constructed, imprimitive) == (100, 8), "example counts")
    print(f"{constructed + imprimitive} checks passed ({constructed} constructed, {imprimitive} imprimitive).")


if __name__ == "__main__":
    main()
