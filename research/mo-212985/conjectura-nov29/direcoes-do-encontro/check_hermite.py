"""Exact finite test of the three-node argument for nodes 0, 1, 2."""

from fractions import Fraction
from math import factorial, isqrt
import json


def shifted_polynomial(nodes, center, row, m):
    coefficients = [1]
    for i, node in enumerate(nodes):
        for _ in range(m-int(i == row)):
            updated = [0]*(len(coefficients)+1)
            for k,c in enumerate(coefficients):
                updated[k] += (center-node)*c
                updated[k+1] += c
            coefficients = updated
    return coefficients


def check():
    m = 101
    assert all(m % p for p in range(2,isqrt(m)+1))
    nodes = [0,1,2]
    matrix = []
    for j in range(3):
        row = []
        for i in nodes:
            coeffs = shifted_polynomial(nodes,i,j,m)
            raw = sum(factorial(k)*c for k,c in enumerate(coeffs))
            value, rest = divmod(raw,factorial(m-1))
            assert rest == 0
            assert (value % m != 0) == (i == j)
            row.append(value)
        matrix.append(row)
    a,b,c = matrix
    det = (a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])
           +a[2]*(b[0]*c[1]-b[1]*c[0]))
    assert det % m != 0

    # Each row polynomial is [x(x-1)(x-2)]^(m-1) times two linear factors.
    # On [0,2], the cubic has sup 2/(3 sqrt(3)) < 2/5.
    # The two other factors have product <=4, the interval length is 2,
    # and exp(2)<8. Use exp(1)<11/4 from the positive factorial series.
    assert sum(Fraction(1,factorial(k)) for k in range(5))+Fraction(1,100) < Fraction(11,4)
    assert Fraction(11,4)**2 < 8 and 25 < 27
    rem = 64*Fraction(2,5)**(m-1)/factorial(m-1)
    size = max(abs(row[0]) for row in matrix)
    q0 = 10**340
    weight = 10**6
    h = isqrt(2*q0)+1
    # Two simultaneous errors at most weight/Q^2 imply an integer
    # row sum of modulus at most this bound, throughout [q0,2*q0].
    limit = 2*h*rem+Fraction(2*h*weight*size,q0*q0)
    assert limit < Fraction(1,10)
    return dict(nodes=nodes, m=m, diagonal_mod_m=[matrix[i][i] % m for i in nodes],
                determinant_mod_m=det % m, first_column_bits=size.bit_length(),
                denominator_min=str(q0), denominator_max=str(2*q0),
                error_numerator=weight, bound_strictly_below="1/10")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    print(json.dumps(check(),indent=2))
