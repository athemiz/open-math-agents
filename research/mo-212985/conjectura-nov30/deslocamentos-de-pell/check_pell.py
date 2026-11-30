#!/usr/bin/env python3
"""Check inert-prime certificates for genuine prime/nonprime overlaps."""

import argparse
import json
from math import isqrt
from pathlib import Path
from subprocess import check_output


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def pell(n, modulus=None):
    r, s = 1, 0
    for _ in range(n):
        r, s = 3 * r + 4 * s, 2 * r + 3 * s
        if modulus is not None:
            r, s = r % modulus, s % modulus
    return r, s


def period(ell):
    r, s = 3 % ell, 2 % ell
    n = 1
    while (r, s) != (1, 0):
        r, s = (3 * r + 4 * s) % ell, (2 * r + 3 * s) % ell
        n += 1
        assert n <= ell + 1
    return n


def prime_sum(binary, cutoff, method):
    return int(check_output([str(binary), str(cutoff), method, '--threads=1'], text=True))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--primesum', type=Path)
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[2]
    overlaps = json.loads((root / 'cross248_controls.json').read_text(encoding='utf8'))['recorded_overlaps']
    certificates = {
        4: (13, 3), 414: (11, 5), 423: (5, 1), 142511: (5, 1), 164637: (3, 1),
        4031808: (5, 1), 4878612: (3, 3), 14793444: (11, 4), 83961758: (5, 2),
        77569266495: (19, 2), 310800308114: (13, 6), 499848655087: (37, 7),
    }
    assert {entry['B'] for entry in overlaps} == set(certificates) | {9}
    for ell in {pair[0] for pair in certificates.values()}:
        d = period(ell)
        assert d == ell + 1
        assert (pell(d, ell * ell) == (1, 0)) == (ell == 13)
    assert period(3) == 4 and period(5) == 6

    for row in overlaps:
        B, p, S = row['B'], row['p'], row['Y']
        U = B * (B + 1) // 2 - S
        X, V = 8 * S + 1, (2 * B + 1) ** 2
        assert V - X == 8 * U and U > 0
        if args.primesum:
            binary = args.primesum.resolve()
            for cutoff, value in ((B, U), (p, S)):
                for method in ('--deleglise_rivat', '--lmo'):
                    assert prime_sum(binary, cutoff, method) == value
        if B == 9:
            assert (S, U, X, V) == (28, 17, 15 ** 2, 19 ** 2)
            continue
        ell, n = certificates[B]
        assert is_prime(ell) and ell % 8 in (3, 5)
        assert 2 * U * X * V % ell != 0
        r, s = pell(n)
        assert r % 2 and s % 2 == 0 and r * r - 2 * s * s == 1
        j, k = (1 + r) // 2, s // 2
        assert j > 1 and j * (j - 1) == 2 * k * k
        L = X + j * (V - X)
        assert L % ell == 0 and L % (ell * ell) != 0
        print(f'B={B} p={p} ell={ell} n={n} j={j} L={L} v_ell(L)=1')

    assert 41 == 7 ** 2 - 2 * 2 ** 2 and 81 == 9 ** 2
    assert 41 + 50 * (81 - 41) == 2041 == 13 * 157
    assert (61 + 20 * pell(24, 3 ** 6)[0]) % 3 ** 6 == 2 * 3 ** 5
    assert [n for n in range(108) if (61 + 20 * pell(n, 3 ** 6)[0]) % 3 ** 6
            in (3 ** 5, 2 * 3 ** 5)] == [24, 48, 60, 84]
    assert [n for n in range(14) if (61 + 20 * pell(n, 13)[0]) % 13 == 0] == [3, 11]


if __name__ == '__main__':
    main()
