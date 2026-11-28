"""Check two exceptional modular offsets against existing exact prefix records."""

from math import isqrt
import json
from pathlib import Path


ROOT = Path(__file__).resolve().parent


def load(filename):
    return json.loads((ROOT / filename).read_bytes())


def triangle(n):
    return n * (n + 1) // 2


def signed(n, p):
    r = n % p
    return r - p if 2 * r > p else r


def check_prime_side():
    data = load('obstrucoes_primas_4bi.json')
    assert data['End'] == 4_000_000_000
    records = data['PrimeTriangular']
    assert len(records) == 6
    first_strict = None
    print('p t b v J 2v-J x z x0 z0')
    for row in records:
        p, b, y, u_prime = (row[key] for key in ('P', 'B', 'Y', 'U'))
        t = (isqrt(8 * y + 1) - 1) // 2
        assert triangle(t) == y
        u, v = triangle(t) - y, triangle(b) - u_prime - y
        assert u == 0 and 0 <= v < b and t <= b <= 2 * t
        j, h, d = b + t + 1, b - t, p - t
        x = signed(2 * u_prime * pow(j, -1, p) - h, p) if j % p else None
        z = signed(-2 * y * pow(t + 1, -1, p) - d, p) if (t + 1) % p else None
        x0 = signed(x * pow(2, -1, p), p) if x is not None else None
        z0 = signed(z * pow(2, -1, p), p) if z is not None else None
        if x0 is not None:
            assert (j * x0 - u + v) % p == 0 and (x0 == 0) == (v == 0)
            if v:
                assert j * abs(x0) >= p - v
        if z0 is not None:
            assert ((t + 1) * z0 - u) % p == 0 and z0 == 0
        assert 2 * v != j
        print(p, t, b, v, j, 2 * v - j, x, z, x0, z0)
        if v and first_strict is None:
            first_strict = p, t, b, v
    assert first_strict == (5, 4, 6, 1)


def check_nonprime_side():
    data = load('cobertura_36t.json')
    assert data['end_inclusive'] == 36_000_000_000_000
    records = data['all_triangular_nonprime_pairs']
    assert len(records) == 21
    count = 0
    print('b t below required_below')
    for row in records:
        b, t, below = (row[key] for key in ('Endpoint', 'Index', 'Below'))
        assert triangle(t) == int(row['Sum'])
        if t >= 3 and t % 2:
            count += 1
            target = (t + 1) // 2
            print(b, t, below, target)
            assert below != target
    assert count == 13


if __name__ == '__main__':
    check_prime_side()
    check_nonprime_side()
