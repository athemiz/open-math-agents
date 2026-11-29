"""Check the reduced-denominator and norm formulas at every crossed level."""

import argparse
from bisect import bisect_left
from collections import Counter
from fractions import Fraction
from itertools import accumulate
import json
from math import gcd, isqrt
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from check_levels import sieve


def triangular(x):
    return x * (x + 1) // 2


def shortest_vector(residue, modulus):
    """Find an exact shortest nonzero vector for the maximum norm."""
    best = (modulus, 0)
    b = 1
    while b <= max(map(abs, best)):
        a = (b * residue) % modulus
        if 2 * a > modulus:
            a -= modulus
        if max(abs(a), b) < max(map(abs, best)):
            best = (a, b)
        b += 1
    return list(best)


def check(stop):
    flags = sieve(6 * stop)
    primes = [p for p in range(2, len(flags)) if flags[p]]
    sums = list(accumulate(primes))
    nonprimes = [b for b in range(1, stop + 100) if not flags[b]]
    lower = list(accumulate(nonprimes))
    small_by_octave = Counter()
    levels_by_octave = Counter()
    survivors = []
    small = []
    level = 1
    direct = []
    for j, (b, c) in enumerate(zip(nonprimes, lower), 1):
        if b > stop:
            break
        root = isqrt(8 * c + 1)
        if root * root == 8 * c + 1:
            pos = bisect_left(sums, c)
            if sums[pos] == c:
                direct.append(c)
        r = j + level
        if triangular(r) > c:
            continue
        assert c - b < triangular(r - 1) and triangular(r + 1) > c
        ell = c - triangular(r)
        g = b - r
        d = 2 * g - 1
        delta = d * d + 8 * ell
        assert 0 <= ell < g and (isqrt(delta)**2 == delta) == (ell == 0)
        least_mass = (2*c + b*d - isqrt(b*b*delta) + 1) // 2
        i = bisect_left(sums, least_mass)
        p, y = primes[i], sums[i]
        e = y - c

        def reaches(mass):
            lhs = b*d - 2*(mass-c)
            return lhs <= 0 or lhs*lhs <= b*b*delta

        assert reaches(y) and not reaches(y-p)
        assert -b < e < p and gcd(b, p) == 1
        common = gcd(b, e)
        den = b // common
        assert Fraction(j*b+e, b).denominator == den
        octave = p.bit_length() - 1
        levels_by_octave[octave] += 1
        if den**4 <= p:
            small_by_octave[octave] += 1
            if len(small) < 20:
                small.append([level, b, p, e, den])

        upper_lower_rank = bisect_left(lower, y)
        endpoint = nonprimes[upper_lower_rank]
        rank = upper_lower_rank + 1 + Fraction(y-lower[upper_lower_rank], endpoint)
        tangent_rank = j + Fraction(e, b)
        # Over t positive ranks, the endpoint excursion is <=2 ceil(t).
        shift = (max(0, e) + b - 1) // b
        assert 0 <= tangent_rank - rank <= Fraction(2*shift**2, b)
        norm = e*e - d*b*e - 2*ell*b*b
        assert 4*norm == (b*d-2*e)**2 - b*b*delta
        assert norm % common**2 == 0
        if norm % p == 0:
            residue = e * pow(b, -1, p) % p
            a1, b1 = shortest_vector(residue, p)
            size = max(abs(a1), abs(b1))
            assert (a1*b-b1*e) % p == 0
            if norm:
                assert size >= d or (1+d+2*ell)*size**2 >= p
                if b*b*delta > p*p:
                    assert norm < 0 and norm*norm < p*p*b*b*delta
                    assert den**4 * delta > b*b
            survivors.append(dict(k=level, B=b, p=p, t=r, ell=ell, e=e,
                                  d=d, norm=norm, denominator=den,
                                  shortest_vector=[a1, b1], max_norm=size))
        level += 1
    assert [triangular(row["t"]) for row in survivors
            if row["ell"] == row["e"] == 0] == direct
    return dict(lower_cutoff=stop, levels=level-1, direct_triples=direct,
                first_power_survivors=survivors, first_small_denominators=small,
                octave_counts=[dict(log2_p=k, levels=v, denominator_fourth_power_le_p=small_by_octave[k])
                               for k, v in sorted(levels_by_octave.items())])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stop", type=int, default=1_000_000)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if args.stop < 100:
        parser.error("--stop must be at least 100")
    record = json.dumps(check(args.stop), indent=2) + "\n"
    if args.output:
        args.output.write_text(record, encoding="utf-8")
    else:
        print(record, end="")
