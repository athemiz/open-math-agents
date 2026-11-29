"""Check FourPairs.md with exact Laurent polynomials and rational log bounds.

The variables x, t = log(x), and ell = log(alpha) are formal during the
determinant calculations. The positive rational alpha supplies every shift
multiplier alpha**j. Only the final inequalities use bounds for real log(alpha).
"""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations, permutations
from math import prod


A = Fraction(7, 16)
B = Fraction(3, 16)
C = Fraction(-35, 512)


def add(*polynomials):
    result = defaultdict(Fraction)
    for polynomial in polynomials:
        for powers, coefficient in polynomial.items():
            result[powers] += coefficient
    return {powers: coefficient for powers, coefficient in result.items() if coefficient}


def monomial(coefficient, x=0, t=0, ell=0):
    return {(x, t, ell): Fraction(coefficient)} if coefficient else {}


def scale(polynomial, coefficient, x=0):
    return {(px + x, pt, pe): value * coefficient
            for (px, pt, pe), value in polynomial.items() if value * coefficient}


def multiply(left, right):
    result = defaultdict(Fraction)
    for (lx, lt, le), a in left.items():
        for (rx, rt, re), b in right.items():
            result[lx + rx, lt + rt, le + re] += a * b
    return {powers: coefficient for powers, coefficient in result.items() if coefficient}


def determinant(rows):
    terms = []
    for columns in permutations(range(4)):
        inversions = sum(left > right for left, right in combinations(columns, 2))
        term = monomial((-1)**inversions)
        for row, col in enumerate(columns):
            term = multiply(term, rows[row][col])
        terms.append(term)
    return add(*terms)


def through(polynomial, minimum_x_power):
    return {powers: value for powers, value in polynomial.items() if powers[0] >= minimum_x_power}


def expansion(alpha, offset, perturb):
    """The three given terms at x*alpha**offset, with an optional fifth-order tail."""
    multiplier = alpha**offset
    terms = [
        monomial(multiplier, x=1),
        monomial(A/multiplier, x=-1),
        monomial(C/multiplier**3, x=-3),
        monomial(B/multiplier**3, x=-3, t=1),
        monomial(B*offset/multiplier**3, x=-3, ell=1),
    ]
    if perturb:
        # Use the same tail whenever two pairs share an endpoint.
        terms.extend((monomial((offset + 1)/multiplier**5, x=-5, t=2),
                      monomial((1 - offset)/multiplier**5, x=-5, ell=1)))
    return add(*terms)


def log_bounds(alpha, terms=12):
    """Bound log(alpha) by the atanh series and its geometric tail."""
    ratio = (alpha - 1)/(alpha + 1)
    lower = sum(2 * ratio**(2*j + 1)/(2*j + 1) for j in range(terms))
    tail = 2 * ratio**(2*terms + 1)/((2*terms + 1) * (1 - ratio**2))
    return lower, lower + tail


def check_case(alpha, starts, step, q, perturb):
    lam = alpha**step
    d1 = A * (1/lam - lam)
    d2 = B * (1/lam**3 - lam)
    d3_constant = C * (1/lam**3 - lam)
    d3_log = B * step/lam**3

    full_rows = []
    scaled_rows = []
    for offset in starts:
        u = expansion(alpha, offset, perturb)
        v = expansion(alpha, offset + step, perturb)
        delta = add(v, scale(u, -lam))
        full_rows.append((monomial(1), scale(multiply(u, u), q**2),
                          scale(multiply(u, v), q**2), scale(multiply(v, v), q**2)))

        w = alpha**(2*offset)
        second = scale(multiply(u, u), 1, x=-2)
        third = scale(add(multiply(u, delta), monomial(-d1)), 1, x=2)
        fourth = scale(multiply(delta, delta), 1, x=2)
        assert through(second, -1) == monomial(w)
        assert through(third, -1) == add(
            monomial((d3_constant + A*d1)/w),
            monomial(d2/w, t=1),
            monomial((d3_log + d2*offset)/w, ell=1),
        )
        assert through(fourth, -1) == monomial(d1**2/w)
        scaled_rows.append((monomial(1), second, third, fourth))

    # This evaluates the proposed leading coefficient without the Laurent
    # determinant routine. The Lagrange sum is the divided difference of
    # the values tau_j/ell at the nodes w_j.
    nodes = [alpha**(2*offset) for offset in starts]
    vandermonde = prod(right - left for left, right in combinations(nodes, 2))
    divided = sum(Fraction(offset) / prod(node - other for other in nodes if other != node)
                  for node, offset in zip(nodes, starts))
    unscaled_coefficient = -vandermonde * divided / prod(nodes)
    leading = d2 * d1**2 * unscaled_coefficient
    assert leading > 0

    full = determinant(full_rows)
    scaled = determinant(scaled_rows)
    assert scaled == scale(full, Fraction(1, q**6), x=2)
    assert through(scaled, -1) == monomial(leading, ell=1)
    assert through(full, -3) == monomial(q**6 * leading, x=-2, ell=1)

    # The row conversion contributes 1/prod(w), and tau = log(w)/2.
    log_low, log_high = log_bounds(alpha)
    assert abs(unscaled_coefficient) * log_low >= vandermonde/(6 * nodes[-1]**3 * prod(nodes))
    width = starts[-1] + step
    # In this sample, use log(alpha) as 1/D and width*log(alpha) as W/D.
    assert leading * log_low >= Fraction(49, 32) * log_high**9 / alpha**(14*width)


def main():
    assert C == Fraction(7, 32) - 3*A**2/2
    cases = (
        ((0, 1, 2, 3), 1),
        ((0, 1, 3, 6), 2),
        ((0, 2, 5, 9), 4),
        ((0, 3, 8, 10), 2),
    )
    count = 0
    for alpha in (Fraction(17, 16), Fraction(7, 6), Fraction(3, 2)):
        for starts, step in cases:
            for q, perturb in ((1, False), (7, True)):
                check_case(alpha, starts, step, q, perturb)
                count += 1
    print(f"{count} exact Laurent determinants, scaled rows, and rational lower bounds verified")


if __name__ == "__main__":
    main()
