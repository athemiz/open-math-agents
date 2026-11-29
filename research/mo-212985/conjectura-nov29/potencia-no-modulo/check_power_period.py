from fractions import Fraction
from math import factorial, isqrt


def triangle(index):
    return index * (index + 1) // 2


def is_triangle(value):
    discriminant = 8 * value + 1
    return isqrt(discriminant) ** 2 == discriminant


def is_prime(value):
    return value > 1 and all(value % divisor for divisor in range(2, isqrt(value) + 1))


def check_constants():
    assert 31**5 > 256 * factorial(8)
    assert Fraction(1, 2 * 50) + Fraction(102, 100) == Fraction(103, 100)
    assert Fraction(103, 100) < Fraction(3, 100) * 50
    assert Fraction(3, 5) * Fraction(101, 100) * Fraction(53, 100) < Fraction(1, 3)


def check_model(base, i, d, c):
    g, q = base**i, base**d
    a, u = g * q, g * g * q
    h, j = c * g, (2 // c) * a
    t, b = (j - h - 1) // 2, (j + h - 1) // 2
    y = triangle(t)
    assert u == triangle(b) - y
    assert 8 * y + 1 == g * g * ((2 // c) * q - c) ** 2

    if c == 1:
        first_index = (g - 1) // 2
        residues = (first_index, t)
        expected_earlier = [first_index]
        assert y % u == triangle(first_index)
        assert y == (q - 1) // 2 * u + triangle(first_index)
        next_multiple = (3 * q - 1) // 2
    else:
        residues = (t, b)
        expected_earlier = []
        if q > 3:
            nu = (5 * q) % 8
            assert nu in (1, 3, 5, 7)
            assert 8 * (y % u) + 1 == g * g * (4 + nu * q)
        assert is_triangle(y % u) == (y < u)
        next_multiple = q - 1

    checked = 0
    expected_indices = expected_earlier + [t, b, t + a]
    direct_indices = []
    for r in range(t + a + 1):
        applies = (triangle(r) - y) % u == 0
        if applies:
            direct_indices.append(r)
        assert applies == (r % a in residues)
        checked += 1
    assert direct_indices == expected_indices
    assert triangle(t + a) - y == next_multiple * u

    if u <= 100_000:
        # Test the full ordinary period if it is small and verify its reduction.
        for r in range(u):
            assert ((triangle(r) - y) % u == 0) == (r % a in residues)
            checked += 1

    if g > q * q and q > 50:
        modulus = a * q
        assert (g * g) % modulus == 0
        jump = modulus // 3
        for offset in (-jump, -1, 0, 1, jump - 1, jump):
            assert ((8 * (y + offset) + 1) % modulus == 0) == (offset == 0)
        return checked, True
    return checked, False


def main():
    check_constants()
    models = checks = upper_tests = 0
    for base in range(3, 79, 2):
        if not is_prime(base):
            continue
        for i in range(1, 10):
            for d in range(1, 10):
                if base ** (i + d) > 20_000:
                    break
                for c in (1, 2):
                    checked, upper_test = check_model(base, i, d, c)
                    models += 1
                    checks += checked
                    upper_tests += upper_test

    # Large algebraic controls for the local test, with no claim of prime-prefix equality.
    for c in (1, 2):
        base, i, d = 3, 10_019, 8
        g, q = base**i, base**d
        y = (g * g * ((2 // c) * q - c) ** 2 - 1) // 8
        modulus = g * q * q
        assert g > q * q and (8 * y + 1) % modulus == 0
        for offset in (-modulus // 3, -1, 0, 1, modulus // 3):
            assert ((8 * (y + offset) + 1) % modulus == 0) == (offset == 0)
        upper_tests += 1

    assert triangle(7) % 17 == 11 and not is_triangle(11)
    print(f"{models:,} models, {checks:,} index checks, {upper_tests:,} upper-jump controls")


if __name__ == "__main__":
    main()
