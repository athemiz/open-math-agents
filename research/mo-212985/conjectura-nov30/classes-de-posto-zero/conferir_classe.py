#!/usr/bin/env python3
"""Verify the base Cassels pairing and enumerate the new prime classes."""

import argparse
import json
from math import isqrt
from pathlib import Path
from subprocess import run


def is_prime(n):
    return n >= 2 and all(n % q for q in range(2, isqrt(n) + 1))


def legendre(a, p):
    value = pow(a, (p - 1) // 2, p)
    return -1 if value == p - 1 else value


def split_signature(d):
    return d % 8 == 1 and (legendre(3, d), legendre(5, d), legendre(7, d)) == (1, 1, -1)


def governing_symbol(d):
    x = next(r for r in range(1, d) if r * r % d == 3)
    y = next(r for r in range(1, d) if r * r % d == 10)
    signs = {legendre((1 + a) * (3 + b), d) for a in (x, -x) for b in (y, -y)}
    assert len(signs) == 1 and 0 not in signs
    return signs.pop(), x, y


def check_reference():
    d = 241
    assert is_prime(d) and split_signature(d)
    s0, t0, h0 = 3, 1, 5
    r1, t1, h1 = 29, 1, 7
    assert s0 * s0 + d * t0 * t0 == 10 * h0 * h0
    assert r1 * r1 + 2 * d * t1 * t1 == 27 * h1 * h1

    # The second Hilbert argument is d, a local square at 2, 3 and 5.
    assert d % 8 == 1 and legendre(d, 3) == legendre(d, 5) == 1
    s, r = 2, -1
    assert (s * s + d) % 7 == (r * r + 2 * d) % 7 == 0
    assert ((s0 * s + d * t0) % 7, (r1 * r + 2 * d * t1) % 7) == (2, 5)

    s, r = -s0 * pow(h0, -1, d) % d, -r1 * pow(h1, -1, d) % d
    assert (s * s % d, r * r % d) == (10, 27)
    L0, L1 = s0 * s - 10 * h0, r1 * r - 27 * h1
    assert (L0 % d, L1 % d) == (-100 % d, -378 % d)
    assert legendre(L0 * L1, d) == -1

    # Norms in Smith's construction with the common multiplier b=2.
    triples = ((1, 1, 3), (6, 2, 10), (22, 4, 30))
    assert tuple(x * x - radicand * y * y for x, y, radicand in triples) == (-2, -4, 4)
    assert governing_symbol(d) == (-1, 56, 97)
    assert (1 + 56) * (3 + 97) % d == 157


def verify_with_pari(executable, values):
    commands = [f'for(i=1,#{values}, d={values}[i]; '
                'v=ellrank(ellinit([0,34*d,0,189*d^2,0])); print([d,v[1],v[2]]));',
                'quit', '']
    result = run([str(executable), '-q', '-f'], input='\n'.join(commands),
                 text=True, capture_output=True, check=True)
    assert not result.stderr.strip(), result.stderr
    assert [json.loads(row) for row in result.stdout.splitlines() if row.strip()] == [
        [d, 0, 0] for d in values
    ]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--gp', type=Path, help='optional independent PARI rank bounds')
    args = parser.parse_args()
    check_reference()
    candidates = [d for d in range(17, 4001, 8) if is_prime(d) and split_signature(d)]
    excluded = [d for d in candidates if governing_symbol(d)[0] == -1]
    print(f'Base d=241: explicit Cassels product -1. Candidates through 4000: {len(candidates)}.')
    print(f'Excluded by the governing symbol ({len(excluded)}): {excluded}')
    if args.gp:
        verify_with_pari(args.gp.resolve(), excluded)
        print('PARI independently returns both rank bounds 0 for every listed exclusion.')


if __name__ == '__main__':
    main()
