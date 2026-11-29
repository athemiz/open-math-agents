"""Enumerate and evaluate the squarefree classes of lower cutoffs through 36 trillion."""

from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path
from subprocess import check_output
from time import perf_counter


LIMIT = 36_000_000_000_000
CLASS_LIMIT = 97
METHODS = ('deleglise_rivat', 'lmo')
HERE = Path(__file__).resolve().parent


def triangular(index):
    return index * (index + 1) // 2


def squarefree_parts(limit):
    return [d for d in range(1, limit + 1)
            if all(d % (j*j) for j in range(2, isqrt(d) + 1))]


def fundamental_unit(radicand):
    """Return the first convergent of sqrt(radicand) with Pell norm +1.

    Any positive norm-one solution satisfies Legendre's strict inequality
    because x/y - sqrt(D) = 1 / (y * (x + y * sqrt(D))). The first such
    convergent therefore has the smallest positive denominator and center.
    """
    root = isqrt(radicand)
    if root * root == radicand:
        return None
    offset, denominator, coefficient = 0, 1, root
    p_prev, p = 0, 1
    q_prev, q = 1, 0
    while True:
        p_prev, p = p, coefficient * p + p_prev
        q_prev, q = q, coefficient * q + q_prev
        if p*p - radicand*q*q == 1:
            return p, q
        offset = denominator * coefficient - offset
        next_denominator, residue = divmod(radicand - offset*offset, denominator)
        assert residue == 0 and next_denominator > 0
        denominator = next_denominator
        coefficient = (root + offset) // denominator


def pell_cutoffs(limit, parts):
    cutoffs, families = [], []
    for d in parts:
        radicand = 8*d
        unit = fundamental_unit(radicand)
        if unit is None:
            assert d == 2
            families.append({'part': d, 'fundamental_unit': None, 'count': 0})
            continue
        x0, y0 = unit
        # Reducing the radicand by 4 replaces y by 2y. The first norm-one
        # power with even second coordinate is the first power or its square.
        reduced_x, reduced_y = fundamental_unit(2*d)
        if reduced_y % 2:
            reduced_x, reduced_y = reduced_x**2 + 2*d*reduced_y**2, 2*reduced_x*reduced_y
        assert (x0, 2*y0) == (reduced_x, reduced_y)
        prev, x = 1, x0
        pair_x, pair_y = x0, y0
        exponent = 1
        while (x - 1) // 2 <= limit:
            assert x % 2 == 1 and x == pair_x and x*x - radicand*pair_y*pair_y == 1
            cutoff = (x - 1) // 2
            assert triangular(cutoff) == d * pair_y * pair_y
            cutoffs.append((cutoff, d, exponent, pair_y))
            prev, x = x, 2*x0*x - prev
            pair_x, pair_y = x0*pair_x + radicand*y0*pair_y, y0*pair_x + x0*pair_y
            exponent += 1
        assert x == pair_x
        families.append({'part': d, 'fundamental_unit': [x0, y0], 'count': exponent - 1,
                         'first_omitted': (x - 1) // 2})
    cutoffs.sort()
    assert len({row[0] for row in cutoffs}) == len(cutoffs)
    return cutoffs, families


def square_class(value, parts):
    for d in parts:
        quotient, residue = divmod(value, d)
        if residue == 0 and isqrt(quotient) ** 2 == quotient:
            return d
    return None


def base_primes(limit):
    sieve = bytearray(b'\x01') * (limit + 1)
    sieve[0:2] = b'\x00\x00'
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            start = p*p
            sieve[start:limit+1:p] = b'\x00' * ((limit-start)//p+1)
    return [p for p in range(2, limit + 1) if sieve[p]]


def least_divisor(n, primes, max_sieved):
    if n == 1:
        return None
    root = isqrt(n)
    if root > max_sieved:
        primes = base_primes(root)
    for p in primes:
        if p > root:
            break
        if n % p == 0:
            return p
    return n


def prime_sum(executable, cutoff, method, threads):
    return int(check_output([str(executable), str(cutoff), '--' + method, f'-t{threads}']))


def certify_mass(executable, cutoff, threads):
    first, second = (prime_sum(executable, cutoff, method, threads) for method in METHODS)
    assert first == second, (cutoff, first, second)
    return first


def upper_crossing(executable, value, threads):
    lo, hi = 1, 2
    while prime_sum(executable, hi, METHODS[0], threads) < value:
        lo, hi = hi, 2*hi
    while hi - lo > 1:
        mid = (lo + hi)//2
        if prime_sum(executable, mid, METHODS[0], threads) < value:
            lo = mid
        else:
            hi = mid
    before = certify_mass(executable, hi - 1, threads)
    at = certify_mass(executable, hi, threads)
    assert before < value <= at and at - before == hi
    return {'prime': hi, 'before': before, 'at': at, 'exact': at == value}


def enumerate_and_check(executable, threads):
    parts = squarefree_parts(CLASS_LIMIT)
    cutoffs, families = pell_cutoffs(LIMIT, parts)
    brute_max = 10_000
    brute = {(b, d) for b in range(1, brute_max + 1)
             if (d := square_class(triangular(b), parts)) is not None}
    assert brute == {(b, d) for b, d, _, _ in cutoffs if b <= brute_max}
    max_sieved = isqrt(cutoffs[-1][0])
    primes = base_primes(max_sieved)
    rows = []
    for pos, (b, d, exponent, y) in enumerate(cutoffs, start=1):
        divisor = least_divisor(b, primes, max_sieved)
        mass = certify_mass(executable, b, threads)
        value = triangular(b) - mass
        root = isqrt(8*value+1)
        t = (root - 1)//2 if root*root == 8*value+1 else None
        part = square_class(value, parts) if t is not None else None
        row = {'b': b, 'part_b': d, 'pell_exponent': exponent, 'pell_y': y,
               'least_prime_divisor': divisor, 'prime_cutoff': divisor == b,
               'prime_sum': mass, 'nonprime_sum': value,
               'triangular_index': t, 'part_t_at_most_97': part}
        if divisor != b and t is not None and part is not None:
            row['upper'] = upper_crossing(executable, value, threads)
        rows.append(row)
        if pos % 32 == 0 or pos == len(cutoffs):
            print(f'{pos}/{len(cutoffs)} cutoffs checked through {b}', flush=True)
    eligible = [row for row in rows if not row['prime_cutoff']]
    lower_hits = [row for row in eligible if 'upper' in row]
    triples = [row for row in lower_hits if row['upper']['exact']]
    assert [(row['b'], row['triangular_index'], row['nonprime_sum']) for row in lower_hits] == [
        (1, 1, 1), (9, 7, 28),
    ]
    assert [(row['nonprime_sum'], row['upper']['prime']) for row in triples] == [(28, 11)]
    return {'inclusive_cutoff_bound': LIMIT, 'inclusive_class_bound': CLASS_LIMIT,
            'prime_sum_methods': list(METHODS), 'families': families, 'rows': rows,
            'summary': {'class_count': len(parts), 'cutoff_count': len(rows),
                        'prime_cutoff_count': len(rows) - len(eligible),
                        'eligible_cutoff_count': len(eligible), 'brute_cutoff_limit': brute_max,
                        'eligible_triangular_values': [row['nonprime_sum'] for row in eligible
                                                       if row['triangular_index'] is not None],
                        'lower_hits_in_requested_classes': [row['nonprime_sum'] for row in lower_hits],
                        'triple_hits': [row['nonprime_sum'] for row in triples],
                        'cutoffs_per_class': dict(sorted(Counter(row['part_b'] for row in rows).items()))}}


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--primesum', type=Path, required=True)
    parser.add_argument('--threads', type=int, default=1)
    parser.add_argument('--write', action='store_true', help='write rather than compare the certificate')
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError('This verifier requires assertions')
    start = perf_counter()
    record = enumerate_and_check(args.primesum.resolve(strict=True), args.threads)
    encoded = (json.dumps(record, indent=2) + '\n').encode('ascii')
    result = HERE / 'small_endpoints.json'
    if args.write:
        result.write_bytes(encoded)
    else:
        assert result.read_bytes() == encoded
    print(json.dumps(record['summary'], sort_keys=True))
    print(f'SHA-256 {sha256(encoded).hexdigest()} in {perf_counter() - start:.2f}s')


if __name__ == '__main__':
    main()
