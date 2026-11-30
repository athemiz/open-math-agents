#!/usr/bin/env python3
"""Check composite classes, residue graphs, and positive-rank witnesses."""

import argparse
from fractions import Fraction
from itertools import combinations, product
from math import gcd, prod
from pathlib import Path

from conferir_classe import check_reference, governing_symbol, is_prime, legendre, verify_with_pari


EXAMPLES = (
    (241, 3169),       # Empty graph, positive rank.
    (409, 769, 1489),  # Empty graph on three vertices.
    (241, 1129),       # One edge and opposite signs, rank zero.
    (241, 1009, 1801), # A path and exactly one nonresidue for 7, rank zero.
    (241, 1009, 4129), # One edge and an isolated vertex, positive rank.
    (241, 601, 769, 2689), # Complete bipartite graph, degenerate weighted form.
)

POINTS = {
    763729: (Fraction(27355674282961, 167961600),
             Fraction(9400021889801322415591, 2176782336000), (8, 20)),
    1004044801: (Fraction(380738621784778953561, 9349923025),
                 Fraction(10382859687668156603537466218616, 904090806902375), (16, 20)),
}


def dot(a, b):
    return (a & b).bit_count() % 2


def image(matrix, vector):
    return sum(dot(row, vector) << i for i, row in enumerate(matrix))


def kernel_basis(matrix):
    rows = list(matrix)
    pivots = []
    for column in range(len(rows)):
        pivot = next((i for i in range(len(pivots), len(rows)) if rows[i] >> column & 1), None)
        if pivot is None:
            continue
        index = len(pivots)
        rows[index], rows[pivot] = rows[pivot], rows[index]
        for i in range(len(rows)):
            if i != index and rows[i] >> column & 1:
                rows[i] ^= rows[index]
        pivots.append(column)
    return tuple((1 << free) | sum((rows[i] >> free & 1) << column
                                   for i, column in enumerate(pivots))
                 for free in range(len(rows)) if free not in pivots)


def graph_matrix(size, edges):
    adjacency = [0] * size
    for i, j in edges:
        adjacency[i] |= 1 << j
        adjacency[j] |= 1 << i
    laplacian = tuple(row | ((row.bit_count() % 2) << i) for i, row in enumerate(adjacency))
    return adjacency, laplacian


def weighted_radical(basis, eta):
    matrix = tuple(sum(dot(x & eta, y) << j for j, y in enumerate(basis)) for x in basis)
    radical = []
    for coefficients in kernel_basis(matrix):
        vector = 0
        for i, element in enumerate(basis):
            if coefficients >> i & 1:
                vector ^= element
        radical.append(vector)
    return radical


def in_span(target, vectors):
    pivots = {}
    for vector in vectors:
        while vector:
            leading = vector.bit_length()
            if leading not in pivots:
                pivots[leading] = vector
                break
            vector ^= pivots[leading]
    while target:
        leading = target.bit_length()
        if leading not in pivots:
            return False
        target ^= pivots[leading]
    return True


def support_witness(laplacian, radical, eta):
    """Return a nonzero union of C and H that passes the allocation equations."""
    # If Dw lies in the column space of L, then w lies in the weighted radical.
    for coefficients in product((False, True), repeat=len(radical)):
        w = 0
        for chosen, vector in zip(coefficients, radical):
            if chosen:
                w ^= vector
        # The matrix is symmetric, so the indexed rows are also its columns.
        if w and in_span(w & eta, (row for i, row in enumerate(laplacian) if w >> i & 1)):
            return w
    return 0


def surviving_assignments(adjacency, laplacian, eta):
    """Check the local character rules directly against the two matrix equations."""
    survivors = []
    for allocation in product(range(3), repeat=len(adjacency)):
        a, c, h = (sum(1 << i for i, label in enumerate(allocation) if label == j) for j in range(3))
        valid = True
        for i, (label, neighbours) in enumerate(zip(allocation, adjacency)):
            sign = eta >> i & 1
            if label == 0:
                valid &= dot(neighbours, c) == dot(neighbours, h) == 0
            elif label == 1:
                valid &= dot(neighbours, a) == 0 and dot(neighbours, h) == sign
            else:
                valid &= dot(neighbours, a) == 0 and dot(neighbours, c) == sign
        equation = image(laplacian, c) == image(laplacian, h) == eta & (c | h)
        assert valid == equation
        if valid:
            survivors.append((c, h))
    return survivors


def check_all_graphs():
    """Exhaust all graphs, weight masks, and allocations through four vertices."""
    examined = 0
    for size in range(1, 5):
        edges = tuple(combinations(range(size), 2))
        for flags in product((False, True), repeat=len(edges)):
            graph = tuple(edge for edge, flag in zip(edges, flags) if flag)
            adjacency, laplacian = graph_matrix(size, graph)
            basis = kernel_basis(laplacian)
            kernel = [w for w in range(1 << size) if image(laplacian, w) == 0]
            assert len(kernel) == 1 << len(basis)
            for eta in range(1 << size):
                survivors = surviving_assignments(adjacency, laplacian, eta)
                witness = support_witness(laplacian, weighted_radical(basis, eta), eta)
                assert (not witness) == (survivors == [(0, 0)])
                assert witness in {c | h for c, h in survivors}
                if not witness:
                    assert all(w & eta for w in kernel if w)
                    original_masks = sum(image(laplacian, w) & ~eta == 0 for w in range(1 << size))
                    assert original_masks == 1 << eta.bit_count()
                examined += 3 ** size
    print(f'Exhaustive graph checks: {examined} allocations through four vertices')


def check_base(d, factors):
    assert d % 8 == 1 and legendre(d, 3) == legendre(d, 5) == 1
    assert all(legendre(value, q) == 1 for q in factors for value in (10, 27, -27, -20))
    base = 1 if legendre(d, 7) == 1 else 241
    assert base % 8 == 1 and all(legendre(d * base, q) == 1 for q in (3, 5, 7))
    if base == 1:
        # The marked cover has the base rational point h=t=1, s=3, r=5.
        assert 3 ** 2 + 1 == 10 and 5 ** 2 + 2 == 27
    else:
        assert all(legendre(value, 7) == 1 for value in (-d, -2 * d, 11, 31 * d))
    return base


def check_infinite_order(d, x, y, expected):
    assert y != 0 and y * y == x * (x + 7 * d) * (x + 27 * d)
    counts = []
    for q in (11, 17):
        assert gcd(q, 2 * 3 * 5 * 7 * d) == 1
        counts.append(1 + q + sum(legendre(t * (t + 7 * d) * (t + 27 * d), q) for t in range(q)))
    assert tuple(counts) == expected and gcd(*counts) == 4
    # Both good reductions together bound the total rational torsion by four.
    assert counts[1] % 11 != 0 and counts[0] % 17 != 0
    print(f'  Infinite-order point: ({x}, {y}); reductions at 11,17 have orders {counts}')


def check_factors(factors):
    factors = tuple(sorted(factors))
    if not factors or len(set(factors)) != len(factors) or any(
        not is_prime(q) or q % 8 != 1 or legendre(3, q) != 1 or legendre(5, q) != 1 for q in factors
    ):
        raise ValueError('Expected distinct primes q=1 mod 8 with (3/q)=(5/q)=1')
    pairs = tuple(combinations(range(len(factors)), 2))
    assert all(legendre(factors[i], factors[j]) == legendre(factors[j], factors[i]) for i, j in pairs)
    edges = [(i, j) for i, j in pairs if legendre(factors[i], factors[j]) == -1]
    adjacency, laplacian = graph_matrix(len(factors), edges)
    signs = tuple(legendre(7, q) for q in factors)
    eta = sum((sign == -1) << i for i, sign in enumerate(signs))
    characters = tuple(governing_symbol(q)[0] for q in factors)
    d = prod(factors)
    base = check_base(d, factors)
    basis = kernel_basis(laplacian)
    radical = weighted_radical(basis, eta)
    witness = support_witness(laplacian, radical, eta)
    if len(factors) <= 8:
        survivors = surviving_assignments(adjacency, laplacian, eta)
        assert (not witness) == (survivors == [(0, 0)])
    if d == 299508158281:
        assert edges == [(0, 2), (0, 3), (1, 2), (1, 3)]
        assert eta == 0b0111 and radical == [0b0011] and not witness
    print(f'd={d} factors={factors}, (7/q)={signs}, chi={characters}, comparison d0={base}')
    print(f'  edges={[(factors[i], factors[j]) for i, j in edges]}, '
          f'kernel dimension={len(basis)}, weighted radical dimension={len(radical)}')
    if witness:
        union = tuple(q for i, q in enumerate(factors) if witness >> i & 1)
        print(f'  An allocation with C or H nonempty passes the graph test on the union {union}.')
    qualified = not witness and prod(characters) == -1
    rank_ceiling = eta.bit_count() - 1
    if qualified:
        print(f'  The graph forces all factors into A; the marked pairing is -1; rank ceiling={rank_ceiling}')
    else:
        print('  This graph and character test do not establish the exclusion.')
    if d in POINTS:
        assert qualified and rank_ceiling == 1
        check_infinite_order(d, *POINTS[d])
        print('  The witness attains the rank ceiling.')
    return qualified


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--factors', type=int, nargs='+', help='primes of a custom class')
    parser.add_argument('--gp', type=Path, help='optional independent PARI checks on rank-zero examples')
    args = parser.parse_args()
    check_reference()
    if args.factors:
        check_factors(args.factors)
        return
    check_all_graphs()
    for factors in EXAMPLES:
        assert check_factors(factors)
    if args.gp:
        verify_with_pari(args.gp.resolve(), [272089, 437947369, 468321769])
        print('PARI independently returns rank zero in the three rank-zero controls.')


if __name__ == '__main__':
    main()
