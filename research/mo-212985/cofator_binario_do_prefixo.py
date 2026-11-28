"""Test triangular prime prefixes with C(p) = 2^a times an odd prime power."""

from argparse import ArgumentParser
from bisect import bisect_left, bisect_right
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction
from functools import cache
import json
from math import ceil, floor, isqrt
from pathlib import Path

from prime_power_prefix_check import primes_below


SCALE = 10**18


def log_bounds(x):
    with localcontext() as context:
        context.prec = 40
        center = int(Decimal(x).ln() * SCALE)
    return center - 1, center + 2


@cache
def grid_log(k):
    """Enclose log(k/4096) using the positive atanh series."""
    z = Fraction(k - 4096, k + 4096)
    assert 0 <= z <= Fraction(1, 3)
    partial = 2 * sum(z**(2*j+1) / (2*j+1) for j in range(24))
    tail = 2 * z**49 / (49 * (1 - z*z))
    return floor(partial*SCALE), ceil((partial+tail)*SCALE)


def integer_log_bounds(x):
    power = x.bit_length() - 1
    unit = 2**power
    k, rem = divmod(x * 4096, unit)
    denominator = k * unit
    z = Fraction(rem, denominator)
    # log x = power*log 2 + log(k/4096) + log(1+z).
    lower = z - z*z/2
    upper = lower + z**3/3
    lo2, hi2 = grid_log(8192)
    lo, hi = grid_log(k)
    return power*lo2 + lo + floor(SCALE*lower), power*hi2 + hi + ceil(SCALE*upper)


def finite_interval():
    limit = 905_238_547
    base_primes = list(primes_below(isqrt(limit) + 1))
    count, total = 1, 2
    hits = []
    for low in range(3, limit, 2_000_000):
        stop = min(low + 2_000_000, limit)
        mask = bytearray([1]) * ((stop - low + 1) // 2)
        for q in base_primes[1:]:
            first = max(q*q, (low+q-1)//q*q)
            if first % 2 == 0:
                first += q
            index = (first-low)//2
            if index < len(mask):
                mask[index::q] = bytes(1 + (len(mask)-1-index)//q)
        for index, present in enumerate(mask):
            if present:
                p = low + 2*index
                count += 1
                total += p
                if total % 9 not in (0, 1, 3, 6):
                    continue
                root = isqrt(8*total + 1)
                if root*root == 8*total + 1:
                    hits.append((p, (root-1)//2, total, p*(p+1)//2-total))
    assert (count, total) == (46_263_164, 20_372_548_091_978_929)
    assert [row[0] for row in hits] == [5, 11, 1327, 8539, 1207429, 767241479]
    assert hits[0][-1] == 5 and hits[1][-1] == 38
    divisors = [(461, 811), (5, 7), (3, 19), (3, 23)]
    small_primes = set(primes_below(812))
    for row, (q1, q2) in zip(hits[2:], divisors, strict=True):
        assert q1 != q2 and q1 in small_primes and q2 in small_primes
        assert row[-1] % (q1*q2) == 0
    return dict(primes=count, prime_sum=total, hits=hits)


def share_bounds(log_value):
    u = 1 / log_value
    main = u + u*u/2 + u**3/2
    return main + 3*u**4/10, main + 53*u**4/40


def enumerate_shapes(max_a, use_rational_logs=False):
    upper = 2**(max_a + 2)
    prime_powers = []
    for prime in primes_below(upper):
        if prime % 4 != 3:
            continue
        value, exponent = prime, 1
        while value < upper:
            prime_powers.append((value, prime, exponent))
            value *= prime
            exponent += 1
    prime_powers.sort()
    values = [v for v, _, _ in prime_powers]
    log = cache(integer_log_bounds if use_rational_logs else log_bounds)
    log_two = log(2)
    census = Counter()
    survivors = []
    for a in range(1, max_a + 1):
        q = 2**(a + 1)
        for v, prime, d in prime_powers[bisect_right(values, q//2):bisect_left(values, 2*q)]:
            if 4 * abs(q-v) >= q+v:
                continue
            census["shapes"] += 1
            y = Fraction((q+v)**2, (q-v)**2)
            lp, up = log(prime)
            lsum, usum = log(q+v)
            la, ua = lsum - log_two[1], usum - log_two[0]
            # log(p) lies between y-1 and y+2. Replacing log(p) by
            # log((2p+1)/2) adds less than one unit.
            first = max(0, ceil((y-1)*SCALE-ua) // up)
            last = floor((y+3)*SCALE-la) // lp
            for i in range(first, last+1):
                if (i+d) % 2 == 0:
                    continue
                lower = Fraction(i*lp+la, SCALE)
                upper_log = Fraction(i*up+ua, SCALE)
                if upper_log < 20:
                    continue
                if lower < 19:
                    raise ArithmeticError("logarithm enclosure too wide")
                # For p >= 905238547 and L=log p, 2/p < 2/L^6.
                # log((2p+1)/2) - L < 1/(2p) < 1/(lower-1)^6.
                lower -= 1 / (lower-1)**6
                census["exponents"] += 1
                err = 2 / lower**6
                target = 1 / y
                minimum = share_bounds(upper_log)[0] - err
                maximum = share_bounds(lower)[1] + err
                if minimum <= target <= maximum:
                    survivors.append(dict(a=a, prime=prime, d=d, i=i, q=q, v=v))
    factors = {(2, 11, 1, 16): 3, (16, 183763, 1, 2): 137, (19, 763183, 1, 2): 5}
    assert {(s["a"], s["prime"], s["d"], s["i"]) for s in survivors} == {
        key for key in factors if key[0] <= max_a
    }
    for row in survivors:
        p = ((row["q"]+row["v"])*row["prime"]**row["i"]-1)//2
        divisor = factors[row["a"], row["prime"], row["d"], row["i"]]
        assert 1 < divisor < p and p % divisor == 0
        row.update(p=p, proper_divisor=divisor)
    return dict(max_a=max_a, counts=dict(census), survivors=survivors)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--max-a", type=int, default=20, choices=range(1, 21))
    parser.add_argument("--integer-logs", action="store_true")
    parser.add_argument("--skip-small", action="store_true")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    result = enumerate_shapes(args.max_a, args.integer_logs)
    if not args.skip_small:
        result["finite_interval"] = finite_interval()
    print(json.dumps(result))
    if args.output:
        args.output.write_text(json.dumps(result, indent=2) + "\n", encoding="utf8")
