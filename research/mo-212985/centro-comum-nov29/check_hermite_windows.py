"""Check Hermite's auxiliary polynomials and pivotal congruence exactly."""

from math import factorial, isqrt, lcm, prod


def sidon_form(q, i, j, cross_determinant):
    """Coefficients after clearing 16 and translating the largest exponent."""
    coefficient = 7 * q * q
    translated_terms = (
        (0, coefficient),
        (-2 * i, -coefficient),
        (-2 * j, -coefficient),
        (-2 * (i + j), coefficient),
        (-(i + j), -16 * cross_determinant),
    )
    combined = {}
    for exponent, value in translated_terms:
        combined[exponent] = combined.get(exponent, 0) + value
    return {node: value for node, value in combined.items() if value}


def first_good_prime(denominator, form):
    avoided = denominator * form[0] * prod(-node for node in form if node < 0)
    candidate = 5
    while True:
        if avoided % candidate and all(candidate % d for d in range(2, isqrt(candidate) + 1)):
            return candidate
        candidate += 2


def multiply_by_root(poly, root):
    """Multiply an ascending coefficient list by u-root."""
    result = [0] * (len(poly) + 1)
    for exponent, coefficient in enumerate(poly):
        result[exponent] -= root * coefficient
        result[exponent + 1] += coefficient
    return result


def numerator(form, ell):
    """The numerator polynomial in u = D y, before dividing by (ell-1)!."""
    result = [0] * (ell - 1) + [1]
    for node in form:
        if node != 0:
            for _ in range(ell):
                result = multiply_by_root(result, node)
    return result


def derivative_in_y(poly, denominator):
    """Differentiate P(D y) and return the resulting coefficients in u."""
    return [denominator * exponent * poly[exponent] for exponent in range(1, len(poly))]


def evaluate(poly, node):
    value = 0
    for coefficient in reversed(poly):
        value = value * node + coefficient
    return value


def check_polynomials(denominator, form, ell):
    initial = numerator(form, ell)
    degree = len(initial) - 1
    assert degree == len(form) * ell - 1
    factorial_scale = factorial(ell - 1)
    derivatives = initial
    f_sum = [0] * (degree + 1)
    values = dict.fromkeys(form, 0)
    for order in range(degree + 1):
        for exponent, coefficient in enumerate(derivatives):
            f_sum[exponent] += coefficient
        for node in form:
            scaled_value = evaluate(derivatives, node)
            value, remainder = divmod(scaled_value, factorial_scale)
            assert remainder == 0
            first_order = ell - 1 if node == 0 else ell
            if order < first_order:
                assert value == 0
            elif order == first_order:
                if node == 0:
                    expected = denominator ** (ell - 1) * prod((-other) ** ell for other in form if other)
                else:
                    expected = ell * denominator ** ell * node ** (ell - 1)
                    expected *= prod((node - other) ** ell for other in form if other not in (0, node))
                assert value == expected != 0
            if order >= ell:
                assert value % ell == 0
            values[node] += value
        derivatives = derivative_in_y(derivatives, denominator)
    assert not derivatives

    # Verify F-F'=f as a polynomial identity before cancelling the common
    # factorial. This works at all real arguments, not just at the nodes.
    derivative_sum = derivative_in_y(f_sum, denominator) + [0]
    assert [x - y for x, y in zip(f_sum, derivative_sum)] == initial

    assert all(value == evaluate(f_sum, node) // factorial_scale for node, value in values.items())
    pivotal_residue = pow(denominator, ell - 1, ell)
    for node in form:
        if node < 0:
            pivotal_residue = pivotal_residue * pow(-node, ell, ell) % ell
            assert values[node] % ell == 0
    assert pivotal_residue != 0 and values[0] % ell == pivotal_residue
    weighted_sum = sum(form[node] * values[node] for node in form)
    assert weighted_sum % ell == (form[0] * pivotal_residue) % ell != 0


def check_windows():
    checked = set()
    cases = (
        (1, 1, 1, 1, 19),
        (2, 3, 1, 1, 0),
        (4, 3, 2, 2, -14),  # The merged middle term vanishes exactly.
        (3, 2, 2, 2, 37),
        (2, 5, 3, 3, 101),
        (3, 4, 1, 2, 0),   # Only the integer determinant's term vanishes.
        (1, 2, 1, 2, 29),
        (2, 3, 2, 5, 0),
        (2, 3, 2, 5, 971),
        (5, 3, 3, 8, 1000007),
        (4, 5, 5, 8, -701),
        (3, 7, 9, 11, 243183),
    )
    for q, h, i, j, cross_determinant in cases:
        form = sidon_form(q, i, j, cross_determinant)
        assert max(form) == 0 and form[0] == 7 * q * q
        assert min(form) >= -4 * max(i, j)
        denominator = lcm(q * q, h)
        ell = first_good_prime(denominator, form)
        check_polynomials(denominator, form, ell)
        checked.add((i == j, len(form)))
    assert checked == {(True, 2), (True, 3), (False, 4), (False, 5)}
    print(f"{len(cases)} exact Hermite controls passed (2, 3, 4 and 5 distinct nodes)")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run the checker with assertions enabled.")
    check_windows()
