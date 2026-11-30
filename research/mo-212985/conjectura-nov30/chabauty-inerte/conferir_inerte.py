"""Audit the class-28 isomorphism and the two torsion-count reductions."""

from collections import Counter
from fractions import Fraction
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "descida-da-classe-28"))
from conferir_chabauty import exact_points, models, reduce_value
from conferir_descida import ZERO, add, mul, norm, scale, square


def quartic_good_reduction(f, p, root):
    poly = [reduce_value(value, p, root) for value in f]
    assert poly[-1] != 0
    derivative = [index*poly[index] % p for index in range(1, 5)]
    while derivative:
        inverse = pow(derivative[-1], -1, p)
        while len(poly) >= len(derivative):
            term = poly[-1]*inverse % p
            offset = len(poly)-len(derivative)
            for index, coefficient in enumerate(derivative):
                poly[offset+index] = (poly[offset+index]-term*coefficient) % p
            while poly and poly[-1] == 0:
                poly.pop()
        poly, derivative = derivative, poly
    return len(poly) == 1


def cubic_discriminant(c, a, b):
    terms = [square(mul(c, a)), scale(-4, mul(a, square(a))),
             scale(-4, mul(b, mul(c, square(c)))), scale(-27, square(b)),
             scale(18, mul(c, mul(a, b)))]
    value = ZERO
    for term in terms:
        value = add(value, term)
    return value


def group_order(w, p, root=None):
    if root is None:
        assert pow(2, (p-1)//2, p) == p-1

        def res(value):
            return tuple(Fraction(t).numerator*pow(Fraction(t).denominator, -1, p) % p
                         for t in value)

        points = [(a, b) for a in range(p) for b in range(p)]
    else:
        assert root*root % p == 2

        def res(value):
            return (reduce_value(value, p, root), 0)

        points = [(a, 0) for a in range(p)]
    c, a, b = map(res, w)
    assert res(cubic_discriminant(c, a, b)) != ZERO
    squares = Counter(res(square(y)) for y in points)
    order = 1
    for x in points:
        rhs = add(mul(x, add(mul(x, add(x, c)), a)), b)
        order += squares[res(rhs)]
    return order


def main():
    f, w = models()
    x_t, y_t = exact_points(f)[2]
    mu = (16554, 4539)
    u = (Fraction(6, 34293), Fraction(-107, 34293))
    c, a, b = w
    assert y_t == ZERO
    assert add(mul(x_t, add(mul(x_t, add(x_t, c)), a)), b) == ZERO
    assert add(scale(3, x_t), c) == scale(16, mul(mu, square(u)))
    assert add(add(scale(3, square(x_t)), scale(2, mul(c, x_t))), a) == scale(
        49, mul(square(mu), square(square(u))))
    assert norm(mu) % 71 == 0 and norm(mu) % (71*71) != 0
    assert group_order(w, 11) == 116
    for root in (6, 11):
        assert quartic_good_reduction(f, 17, root)
        assert group_order(w, 17, root) == 24
    print("Direct model isomorphism, nonsingular reductions, and orders 116, 24, 24 verified.")


if __name__ == "__main__":
    main()
