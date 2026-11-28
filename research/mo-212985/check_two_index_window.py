"""Enumerate mixed triangular values by the neighboring triangular level."""

import argparse
import json
from bisect import bisect_right
from fractions import Fraction
from itertools import accumulate
from math import gcd, isqrt
from pathlib import Path
from subprocess import check_output


def tri(index):
    return index * (index + 1) // 2


def interval_primes(low, high):
    limit = isqrt(high)
    small = bytearray([1]) * (limit + 1)
    small[:2] = bytes(2)
    candidates = bytearray([1]) * (high - low + 1)
    for prime in range(2, limit + 1):
        if not small[prime]:
            continue
        if prime * prime <= limit:
            small[prime * prime::prime] = bytes((limit - prime * prime) // prime + 1)
        first = max(prime * prime, -(-low // prime) * prime)
        if first <= high:
            candidates[first - low::prime] = bytes((high - first) // prime + 1)
    return [low + i for i, flag in enumerate(candidates) if flag and low + i >= 2]


def classify(t, base, excess, radius, width, brute=False):
    low, high = base - radius, base + radius
    assert low >= 1 and 0 <= width <= t
    primes = interval_primes(low + 1, high)
    before = bisect_right(primes, base)
    offsets = list(accumulate(primes, initial=0))
    hits = []
    levels = 0
    for i in range(len(offsets)):
        cutoff = low if i == 0 else primes[i-1]
        m = i - before
        aligned = base + m
        lower_change = offsets[i] - offsets[before]
        surplus = lower_change - (tri(aligned) - tri(base))
        assert surplus >= 0
        upper_deviation = abs(surplus - excess) + width * abs(aligned - t)
        smallest_index = aligned - width
        assert smallest_index >= 0
        max_level = 2 * upper_deviation // (smallest_index + 1)
        matches = []
        for level in range(-max_level, max_level + 1):
            levels += 1
            numerator = surplus - excess - level * aligned - tri(level)
            denominator = aligned - t + level
            if denominator:
                shift, remainder = divmod(numerator, denominator)
                shifts = [shift] if not remainder and abs(shift) <= width else []
            else:
                shifts = range(-width, width + 1) if numerator == 0 else []
            for shift in shifts:
                w = aligned + shift + level
                if w < 0:
                    continue
                value = tri(t + shift) + tri(base) - tri(t) - excess + lower_change
                assert tri(w) == value
                matches.append((shift, w))
                hits.append(dict(cutoff=cutoff, signed_prime_count=m,
                                 triangular_shift=shift, mixed_index=w, level=level))
        if brute:
            direct = []
            for shift in range(-width, width + 1):
                value = tri(t + shift) + tri(base) - tri(t) - excess + lower_change
                root = isqrt(8 * value + 1)
                if root * root == 8 * value + 1:
                    direct.append((shift, (root-1)//2))
            assert sorted(matches) == direct
    return dict(triangular_index=t, lower_anchor=base, excess=excess, radius=radius,
                half_width=width, lower_prefixes=len(offsets), levels_tested=levels, hits=hits)


def effective_window():
    base = 36 * 10**12
    radius = 2_300_000
    wheel = 2310
    blocks = -(-radius // wheel)
    phi = sum(gcd(n, wheel) == 1 for n in range(wheel))
    max_surplus = phi * (blocks * radius - wheel * blocks * (blocks - 1) // 2)
    # log(base)>31 and <32. exp(1) is between 2.718 and 2.719
    # by summing the factorial series and bounding its tail geometrically.
    exponential = Fraction(1)
    term = Fraction(1)
    for i in range(1, 11):
        term /= i
        exponential += term
    assert Fraction(2718, 1000) < exponential
    assert exponential + term / 10 < Fraction(2719, 1000)
    assert Fraction(2719, 1000)**31 < base < Fraction(2718, 1000)**32
    # At s=B/60 its product s(2B+1-s) already exceeds B(B+1)/z.
    assert 1 / (31 - Fraction(52,100)) * (1 + Fraction(1,base)) < Fraction(119,3600)
    assert max_surplus < Fraction(base,64) - radius
    assert max_surplus + 60 * radius + 59 < Fraction(base,60)
    return dict(triangular_radius=59, cutoff_radius=radius, maximum_surplus=max_surplus)


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument('--primesum', type=Path)
    args.add_argument('--output', type=Path)
    options = args.parse_args()
    controls = []
    small = set(interval_primes(1, 400))
    prime_sum = list(accumulate(n if n in small else 0 for n in range(401)))
    for base in range(9, 301, 7):
        others = tri(base) - prime_sum[base]
        t = (isqrt(8*others + 1)-1)//2
        controls.append(classify(t, base, others-tri(t), min(23, base-1), min(t, 5), True))
    small_hits = [h for record in controls for h in record['hits']]
    assert any(h['level'] < 0 for h in small_hits) and any(h['level'] > 0 for h in small_hits)
    assert any(h['triangular_shift'] < 0 for h in small_hits) and any(h['triangular_shift'] > 0 for h in small_hits)
    # Published triangular prime sums, with the canonical nonprime overshoot.
    rows = [(4,5,6,1), (7,11,9,0),
            (516,1327,564,144), (2904,8539,3115,1618),
            (328777,1207429,343101,90320), (171790983,767241479,176637805,88415183),
            (1095997277,5122568573,1123993716,201043052),
            (9075459423,44467195021,9284694604,3823534080),
            (693657303293,3698556899839,706985480161,446322466586),
            (1643184242208,8895645933511,1673744414056,121371164572)]
    records = []
    for t,p,base,excess in rows:
        if options.primesum:
            for x,expected in ((p,tri(t)), (base,tri(base)-tri(t)-excess)):
                got = check_output([str(options.primesum.resolve()),str(x),'-d','-t2'], text=True)
                assert int(got) == expected, (x, expected, got)
        assert 0 <= excess < base
        width = min(59, t, base // (2 * (base-t)))
        record = classify(t,base,excess,isqrt(base),width,brute=(base < 1_000_000))
        record['terminal_prime'] = p
        records.append(record)
    data = dict(effective=effective_window(), control_anchors=len(controls), known_anchors=records)
    if options.output:
        options.output.write_text(json.dumps(data, indent=2) + '\n', encoding='utf8')
    for r in records:
        print(r['terminal_prime'],r['lower_prefixes'],len(r['hits']))
    print('Verified exact bounds and',len(controls),'direct-enumeration controls.')


if __name__ == '__main__':
    main()
