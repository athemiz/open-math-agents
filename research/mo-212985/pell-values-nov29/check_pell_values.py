"""Check both genuine prefix sequences at triangular numbers D*y^2, squarefree D <= 7."""

import argparse
from bisect import bisect_right
from itertools import accumulate
import json
from math import isqrt, log
from pathlib import Path
from subprocess import check_output


def triangle(x):
    return x * (x + 1) // 2


def triangular_targets(d, limit):
    coefficient = 8 * d
    if isqrt(coefficient) ** 2 == coefficient:
        return
    v = 1
    while True:
        u = isqrt(1 + coefficient * v * v)
        if u * u == 1 + coefficient * v * v:
            break
        v += 1
    x, y = 1, 0
    while True:
        x, y = x * u + coefficient * y * v, x * v + y * u
        t = (x - 1) // 2
        value = d * y * y
        assert triangle(t) == value
        if value > limit:
            return
        yield (value, d, y, t)


def approx_mass(n):
    w = 2 * log(n)
    term = total = 1
    for j in range(1, min(14, int(w))):
        term *= j / w
        total += term
    return n * n / w * total


def anchor_for(value, side):
    if value < 10000:
        return 2
    low, high = 2, 2 * isqrt(value) + 4
    def approx(n):
        mass = approx_mass(n)
        return mass if side == "prime" else triangle(n) - mass
    while approx(high) < value:
        high *= 2
    while high - low > 1:
        mid = (high + low) // 2
        if approx(mid) < value:
            low = mid
        else:
            high = mid
    return high


def bracket(value, side, primesum, primesieve, threads):
    anchor = anchor_for(value, side)
    mass = int(check_output([primesum, str(anchor), "--deleglise_rivat", f"-t{threads}"]))
    at_anchor = mass if side == "prime" else triangle(anchor) - mass
    scale = max(1.0, log(anchor)) if side == "prime" else 1.0
    radius = max(32, int(2 * scale * (abs(at_anchor - value) // anchor + 1)))
    while True:
        lo, hi = max(0, anchor - radius), anchor + radius
        # Inclusive sieve endpoints. P(lo) is recovered from P(anchor).
        raw = check_output([primesieve, str(lo + 1), str(hi), "-p", "-q"])
        primes = list(map(int, raw.split()))
        offsets = list(accumulate(primes, initial=0))
        base = mass - offsets[bisect_right(primes, anchor)]
        def prefix(n):
            prime_mass = base + offsets[bisect_right(primes, n)]
            return prime_mass if side == "prime" else triangle(n) - prime_mass
        if prefix(lo) < value <= prefix(hi):
            break
        radius *= 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if prefix(mid) < value:
            lo = mid
        else:
            hi = mid
    left, right = prefix(lo), prefix(hi)
    assert left < value <= right and right - left == hi
    return dict(cutoff=hi, before=left, at=right)


def main():
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--primesum", required=True)
    parser.add_argument("--primesieve", required=True)
    parser.add_argument("--limit", type=int, default=10**30)
    parser.add_argument("--threads", type=int, default=2)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    rows = []
    targets = sorted(target for d in (1, 2, 3, 5, 6, 7) for target in triangular_targets(d, args.limit))
    for value, d, y, t in targets:
        row = dict(value=value, squarefree_part=d, square_root_of_quotient=y, triangular_index=t)
        for side in ("nonprime", "prime"):
            row[side] = bracket(value, side, args.primesum, args.primesieve, args.threads)
        rows.append(row)
        print(f"{len(rows)}/{len(targets)} D={d} t={t}", flush=True)
    args.output.write_text(json.dumps(dict(inclusive_limit=args.limit, rows=rows), indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
