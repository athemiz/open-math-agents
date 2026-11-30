"""Independent unit-orbit audit of the auxiliary prime 146983 at B=564."""

from fractions import Fraction

from check_unit_orbits import divide, fundamental_units, multiply, norm, prime, quotient_path


AUXILIARY = 146983


def square_ideal_generator(d, rational_prime):
    """Find a norm-one element with valuations +1,-1 at the two split primes."""
    ell = rational_prime
    constant = (1 - d) // 4
    root = next(r for r in range(ell) if (r*r - r + constant) % ell == 0)
    derivative = (2*root - 1) % ell
    assert derivative
    root += (-(root*root - root + constant) // ell * pow(derivative, -1, ell) % ell) * ell
    ideal_norm = ell * ell
    assert (root*root - root + constant) % ideal_norm == 0
    base_path, base_cycle = quotient_path(d, 1, 2)
    ideal_path, ideal_cycle = quotient_path(d, 1 - 2*root, 2 * ideal_norm)
    anchor = min(base_cycle & ideal_cycle)
    scale = tuple(ideal_norm * element for element in ideal_path[anchor])
    generator = divide(scale, base_path[anchor], d)
    if norm(generator, d) == -ideal_norm:
        unit = tuple(Fraction(z, 2) for z in fundamental_units(d)[-1])
        generator = multiply(generator, unit, d)
    assert norm(generator, d) == ideal_norm
    return tuple(coefficient / ell for coefficient in generator)


def reduce(element, square_root):
    value = element[0] + element[1] * square_root
    return value.numerator * pow(value.denominator, -1, AUXILIARY) % AUXILIARY


def check_cube(residue):
    assert 0 < residue < AUXILIARY
    assert pow(residue, (AUXILIARY - 1) // 3, AUXILIARY) == 1


def main():
    ell = AUXILIARY
    assert prime(ell) and ell % 3 == 1
    common_square, common_root = 1273489, 17985
    assert common_root**2 % ell == common_square % ell
    controls = (
        (1262873, 1327, 140735, 36029, 48188, {2: 71325}),
        (1284377, 1361, 48641, 129097, 36304, {2: 98032, 1361: 1420}),
    )
    for d, step, root, expected_ratio, expected_unit, split in controls:
        assert root**2 % ell == d % ell
        ratio = (common_root + root) * pow(common_root - root, -1, ell) % ell
        assert ratio == expected_ratio and pow(ratio, (ell - 1) // 3, ell) == 52660
        assert d % 8 == 1 and prime(step)
        if step in split:
            assert pow(d, (step - 1) // 2, step) == 1
        else:
            assert pow(d, (step - 1) // 2, step) == step - 1
        unit = tuple(Fraction(z, 2) for z in fundamental_units(d)[1])
        assert reduce(unit, root) == expected_unit
        check_cube(expected_unit)
        for split_prime, expected in split.items():
            s_unit = square_ideal_generator(d, split_prime)
            assert norm(s_unit, d) == 1 and reduce(s_unit, root) == expected
            check_cube(expected)
        print("Radicand", d, "prescribed ratio", ratio, "noncube; all norm-one S-units are cubes")


if __name__ == "__main__":
    main()
