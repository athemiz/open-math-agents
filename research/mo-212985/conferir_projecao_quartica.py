"""Independently check the elementary part of the p=1207429 obstruction."""

from fractions import Fraction
from math import isqrt


PRIME = 271
COEFF_X = -5970992344277661553044038069345554908002361
CONSTANT = -5455590854096451632757958371706502242690072884837221987220043065
U_SCALE = 24
X_TRANSLATION = -1620054886784796822202560


def add(point, other):
    if point is None:
        return other
    if other is None:
        return point
    x, y = point
    u, v = other
    if x != u:
        slope = (v - y) * pow(u - x, -1, PRIME) % PRIME
    elif (y + v) % PRIME == 0:
        return None
    else:
        slope = (3*x*x + 2*x + COEFF_X) * pow(2*y, -1, PRIME) % PRIME
    next_x = (slope*slope - 1 - x - u) % PRIME
    return next_x, (-y + slope*(x - next_x)) % PRIME


def multiply(n, point):
    result = None
    while n:
        if n % 2:
            result = add(result, point)
        point = add(point, point)
        n //= 2
    return result


def reduce(q):
    q = Fraction(q)
    return q.numerator * pow(q.denominator, -1, PRIME) % PRIME


def main():
    p, y, u = 1207429, 54047322253, 4811907078
    a, d, f = 8*y, 8*(y + u), 4*p*(p + 1)
    first, second = a*(f - d), d*(f - a)
    assert isqrt(a*d)**2 != a*d
    assert isqrt((f - d)*(f - a))**2 != (f - d)*(f - a)

    # Check the translated cubic using the two coefficients and the constant.
    r = X_TRANSLATION
    assert 3*r + first + second == U_SCALE**2
    assert 3*r*r + 2*(first + second)*r + first*second == COEFF_X*U_SCALE**4
    assert r*(r + first)*(r + second) == CONSTANT*U_SCALE**6
    assert first*second*(first - second) % PRIME != 0
    assert U_SCALE % PRIME != 0
    for local_prime, expected in ((13, 20), (17, 12)):
        assert first*second*(first - second)*U_SCALE % local_prime != 0
        order = 1 + sum((y*y - x*x*x - x*x - COEFF_X*x - CONSTANT) % local_prime == 0
                        for x in range(local_prime) for y in range(local_prime))
        assert order == expected

    roots = {}
    for residue in range(PRIME):
        roots.setdefault(residue*residue % PRIME, []).append(residue)

    def rhs(x):
        return (x*x*x + x*x + COEFF_X*x + CONSTANT) % PRIME

    count = 1 + sum(len(roots.get(rhs(x), [])) for x in range(PRIME))
    assert count == 280
    odd_part = 35
    p_infinity = (reduce(Fraction(a*d-r, U_SCALE**2)),
                  reduce(Fraction(a*d*f, U_SCALE**3)))
    assert p_infinity[1]**2 % PRIME == rhs(p_infinity[0])
    source = multiply(odd_part, p_infinity)
    assert source == (192, 0)
    assert multiply(2*odd_part, p_infinity) is None

    x_target = reduce(Fraction(a*d*(f+1)-r, U_SCALE**2))
    y_targets = roots[rhs(x_target)]
    assert len(y_targets) == 2
    assert {multiply(odd_part, (x_target, yt)) for yt in y_targets} == {(69, 0)}
    shifted = [(1 + delta) % PRIME for delta in (0, a, d, f)]
    assert all(residue in roots and residue != 0 for residue in shifted)
    print("shifted =", shifted)
    print("minimal coefficients =", (1, COEFF_X % PRIME, CONSTANT % PRIME))
    print("reduced generating point =", p_infinity)
    print("reduced target points =", [(x_target, yy) for yy in y_targets])
    print("P, target projections =", source, (69, 0))


if __name__ == "__main__":
    main()
