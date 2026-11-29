import json
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations
from math import comb, prod
from pathlib import Path

from check_prime_gap_spacing import bareiss, triangle


@dataclass(frozen=True)
class Qsqrt2:
    rational: Q
    radical: Q = Q(0)

    def __bool__(self):
        return bool(self.rational or self.radical)

    def __add__(self, other):
        return Qsqrt2(self.rational + other.rational, self.radical + other.radical)

    def __sub__(self, other):
        return Qsqrt2(self.rational - other.rational, self.radical - other.radical)

    def __mul__(self, other):
        return Qsqrt2(
            self.rational * other.rational + 2 * self.radical * other.radical,
            self.rational * other.radical + self.radical * other.rational,
        )

    def __truediv__(self, other):
        norm = other.rational**2 - 2 * other.radical**2
        return self * Qsqrt2(other.rational / norm, -other.radical / norm)

    def __pow__(self, power):
        return prod((self for _ in range(power)), start=Qsqrt2(Q(1)))


def determinant(matrix, one):
    matrix = [list(row) for row in matrix]
    result = one
    zero = one - one
    for j in range(len(matrix)):
        pivot_row = next((row for row in range(j, len(matrix)) if matrix[row][j]), None)
        if pivot_row is None:
            return zero
        if pivot_row != j:
            matrix[j], matrix[pivot_row] = matrix[pivot_row], matrix[j]
            result = zero - result
        pivot = matrix[j][j]
        result *= pivot
        for k in range(j + 1, len(matrix)):
            factor = matrix[k][j] / pivot
            for column in range(j + 1, len(matrix)):
                matrix[k][column] -= factor * matrix[j][column]
            matrix[k][j] = zero
    return result


def basis(degree):
    return [(i, j) for j in range(degree // 2 + 1) for i in range(degree - 2*j + 1)]


def actual_directions():
    root = Path(__file__).resolve().parents[1]
    source = root / "lower-pair-spacing" / "upper_triangles.json"
    points = []
    for row in json.loads(source.read_text(encoding="utf-8")):
        b, t, p = [row[key] for key in ("cutoff", "index", "terminal_prime")]
        target = triangle(t)
        assert target == row["target"] == triangle(b) - row["lower_prime_sum"]
        assert 0 <= row["upper_sum"] - target < p
        r = Q(2*p + 1, 2*t + 1)
        if 3 <= r <= 6:
            points.append((r, Q(2*t + 1, 4*(b-t)), b))
    return sorted(points)


def check_shear():
    degree = 4
    monomials = basis(degree)
    points = actual_directions()[:len(monomials)]
    assert len(points) == len(monomials) == 9
    assert len({r.denominator for r, _, _ in points}) == 9
    assert len({s.denominator for _, s, _ in points}) == 9
    original = [[r**i * s**j for i, j in monomials] for r, s, _ in points]
    multipliers = [r.denominator**degree * s.denominator**(degree//2) for r, s, _ in points]
    cleared = [[weight * entry for entry in row] for weight, row in zip(multipliers, original)]
    assert all(entry.denominator == 1 for row in cleared for entry in row)
    integral_det = bareiss([[int(entry) for entry in row] for row in cleared])
    rational_det = determinant(original, Q(1))
    assert integral_det != 0 and rational_det == Q(integral_det, prod(multipliers))
    assert abs(rational_det) >= Q(1, prod(multipliers))

    z = 3
    coefficient = Qsqrt2(Q(0), Q(1))
    center = Qsqrt2(Q(5, 7), Q(-1, 3))
    normalized = [
        [Qsqrt2(r/z)**i * (Qsqrt2(s) - coefficient * Qsqrt2(r*r) + center)**j
         for i, j in monomials]
        for r, s, _ in points
    ]
    exponent = sum(i for i, _ in monomials)
    normalized_det = determinant(normalized, Qsqrt2(Q(1)))
    assert normalized_det == Qsqrt2(rational_det / z**exponent)
    nodes = [r/z for r, _, _ in points]
    assert all(
        (right/z - left/z) >= Q(1, z * left.denominator * right.denominator)
        for (left, _, _), (right, _, _) in combinations(points, 2)
    )

    # The exact divided-difference row transform applies to each normalized
    # column even though the ordinate values here come from discrete prefixes.
    divided_rows = [row.copy() for row in normalized]
    for column in range(len(monomials)):
        values = [row[column] for row in normalized]
        divided_rows[0][column] = values[0]
        for order in range(1, len(nodes)):
            values = [
                (values[j+1] - values[j]) / Qsqrt2(nodes[j+order] - nodes[j])
                for j in range(len(nodes) - order)
            ]
            divided_rows[order][column] = values[0]
    vandermonde = prod(y - x for x, y in combinations(nodes, 2))
    assert normalized_det == determinant(divided_rows, Qsqrt2(Q(1))) * Qsqrt2(vandermonde)
    print("9 genuine directions and two sets of distinct reduced denominators")
    print("Lower cutoffs:", [b for _, _, b in points])
    print("Absolute integer cleared determinant bits:", abs(integral_det).bit_length())
    print(f"I={exponent}; exact irrational shear and exact divided-difference equality verified")


def series_product(left, right, terms):
    return [sum(left[i]*right[k-i] for i in range(k+1)) for k in range(terms)]


def check_confluent_node(degree):
    monomials = basis(degree)
    m = len(monomials)
    log = [Q(0)] + [Q((-1)**k, k) for k in range(1, m)]
    one = [Q(1)] + [Q(0)]*(m-1)
    powers = [one]
    for _ in range(degree//2):
        powers.append(series_product(powers[-1], log, m))
    columns = [
        series_product([Q(comb(i, k)) for k in range(m)], powers[j], m)
        for i, j in monomials
    ]
    repeated = determinant(list(zip(*columns)), Q(1))
    assert repeated != 0
    print(f"All {m} nodes coalesced at u=1, exact normalized confluent determinant {repeated}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run the checker with assertions enabled.")
    check_shear()
    for cutoff_degree in (2, 4, 6):
        check_confluent_node(cutoff_degree)
