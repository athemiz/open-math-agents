"""Check the leading exponential-kernel determinant with coalesced column nodes."""

from fractions import Fraction
from itertools import combinations
from math import factorial, prod


def determinant(rows):
    rows = [row.copy() for row in rows]
    value = Fraction(1)
    for col in range(len(rows)):
        pivot = next((i for i in range(col, len(rows)) if rows[i][col]), None)
        if pivot is None:
            return 0
        if col != pivot:
            rows[col], rows[pivot] = rows[pivot], rows[col]
            value = -value
        factor = rows[col][col]
        value *= factor
        for row in rows[col + 1:]:
            ratio = row[col] / factor
            for k in range(col + 1, len(rows)):
                row[k] -= ratio * rows[col][k]
    return value


def check(degree, clustered):
    columns = [(k, j) for k in range(degree + 1)
               for j in range(1 + (degree - k) // 2)]
    m = len(columns)
    nodes = [Fraction(i, 4 * m) for i in range(m)]
    if clustered:
        nodes = [Fraction(1, 8) + u / 997 for u in nodes]
    node_product = prod(v - u for u, v in combinations(nodes, 2))
    cross_product = prod(l - k for (k, _), (l, _) in combinations(columns, 2) if k < l)
    model_term = (node_product * cross_product * prod(factorial(j) for _, j in columns)
                  / prod(factorial(i) for i in range(m)))
    for truncation in (m - 1, m + 1):
        rows = []
        for t in nodes:
            row = []
            for k, j in columns:
                # The j-th derivative in v at v=k of the truncated kernel.
                row.append(sum(t**n * k**(n-j) / factorial(n-j)
                               for n in range(j, truncation + 1)))
            rows.append(row)
        observed = determinant(rows)
        if truncation == m - 1:
            assert observed == model_term
        else:
            assert observed > model_term
    return m


if __name__ == "__main__":
    for degree in range(2, 7):
        m = check(degree, False)
        assert check(degree, True) == m
        print(f"Degree {degree}, {m} columns, both rational node sets verified")
