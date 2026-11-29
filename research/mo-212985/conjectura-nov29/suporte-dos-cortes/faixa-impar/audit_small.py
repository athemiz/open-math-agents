"""Check a smaller interval by enumerating every possible D directly."""

from argparse import ArgumentParser
from array import array
import json
from math import isqrt
from pathlib import Path


def odd_spf(limit):
    result = array('H', [0]) * (limit // 2 + 1)
    for q in range(3, isqrt(limit) + 1, 2):
        if not result[q // 2]:
            for n in range(q * q, limit + 1, 2 * q):
                if not result[n // 2]:
                    result[n // 2] = q
    return result


def support(n, spf):
    if n % 2 == 0:
        n //= 2
    assert n % 2 == 1
    primes = set()
    while n > 1:
        q = spf[n // 2] or n
        primes.add(q)
        while n % q == 0:
            n //= q
    return primes


def audit(limit):
    spf = odd_spf(limit * (isqrt(limit) + 1))
    rows = []
    counts = []
    for h, start, step in [(1, 118, 4), (2, 233, 2)]:
        sparse = direct = 0
        for J in range(start, limit + 1, step):
            lower = support(J, spf)
            if len(lower) > 2:
                continue
            sparse += 1
            gap = J - h
            log_upper = ((J - 1) // h).bit_length()
            product_low = J**3 // (16 * h) + 1
            product_high = (10 * J**3 + 21 * h * log_upper * J**2) // (160 * h)
            D_low = (isqrt(gap**2 + 4 * product_low) - gap) // 2
            if D_low * (D_low + gap) < product_low:
                D_low += 1
            D_low = max(D_low, 2 * J + 1)
            D_high = min((isqrt(gap**2 + 4 * product_high) - gap) // 2,
                         isqrt((J**3 - 1) // h) - gap)
            for D in range(D_low, D_high + 1):
                E = D + gap
                if 2 * E >= 3 * D or D % 4 == 0 or E % 4 == 0:
                    continue
                direct += 1
                if len(lower | support(D, spf) | support(E, spf)) <= 2:
                    rows.append(dict(h=h, J=J, D=D, E=E))
        counts.append(dict(h=h, lower_sparse=sparse, direct_F_and_parity=direct))
    assert not rows, rows
    return dict(J_inclusive=limit, counts=counts, survivors=rows)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--limit', type=int, default=8_192)
    parser.add_argument('--out', type=Path)
    args = parser.parse_args()
    if not 233 <= args.limit <= 16_384:
        parser.error('--limit must lie between 233 and 16384')
    report = json.dumps(audit(args.limit), indent=2) + '\n'
    if args.out:
        args.out.write_text(report, encoding='utf-8', newline='\n')
    print(report, end='')
