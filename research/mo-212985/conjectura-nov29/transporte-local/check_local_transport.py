"""Replay the exact finite model and the sheared boxes on their local prefixes."""

from bisect import bisect_left
from collections import defaultdict
from fractions import Fraction
from itertools import accumulate
import json
from math import floor, isqrt
from pathlib import Path


HERE = Path(__file__).resolve().parent
SOURCE = HERE.parent / "acoplamento-dos-primos" / "quotient-example.json"


def primes_to(limit):
    crossed = bytearray(limit + 1)
    for q in range(2, isqrt(limit) + 1):
        if not crossed[q]:
            crossed[q*q::q] = b"\x01" * (1 + (limit - q*q) // q)
    return {q for q in range(2, limit + 1) if not crossed[q]}


def triangular(n):
    return n * (n + 1) // 2


def floor_fifth_root(n):
    lo, hi = 0, 1
    while hi**5 <= n:
        hi *= 2
    while lo + 1 < hi:
        middle = (lo + hi) // 2
        if middle**5 <= n:
            lo = middle
        else:
            hi = middle
    return lo


def sheared_box(p, t, B, R, Q, S):
    A = Fraction(2*t + 1, 2)
    slope_t, slope_c = p / A, Fraction(p, B)
    bins = defaultdict(list)
    for r in range(R + 1):
        tri, nonprime = slope_t * r, slope_c * r
        x, y = tri % 1, nonprime % 1
        key = (floor(x * Q), floor((y - A*x/B) * Q*S))
        bins[key].append((r, floor(tri), floor(nonprime)))
    best = max(bins.values(), key=len)
    origin = best[0]
    return [tuple(v - u for u, v in zip(origin, entry)) for entry in best[1:]]


def replay():
    fixture = json.loads(SOURCE.read_text(encoding="utf-8"))
    p, t, B, target = (fixture[key] for key in ("p", "t", "B", "target"))
    assert triangular(t) == target
    edits = fixture["lowerSwaps"] + fixture["upperSwaps"]
    limit = max(p + 1000, *(max(s["deleted"], s["inserted"]) for s in edits)) + 10
    genuine = primes_to(limit)
    modified = genuine.copy()
    for move in edits:
        deleted, inserted = move["deleted"], move["inserted"]
        assert min(deleted, inserted) > t
        assert deleted in genuine and inserted not in genuine
        factors = move["factors"]
        a, b, c = factors
        assert len(set(factors)) == 3 and all(q in genuine and q**4 > inserted for q in factors)
        assert a*b*c == inserted
        modified.remove(deleted)
        modified.add(inserted)

    primes = sorted(modified)
    nonprimes = [n for n in range(1, limit + 1) if n not in modified]
    prime_sums = list(accumulate(primes, initial=0))
    nonprime_sums = list(accumulate(nonprimes, initial=0))
    i = primes.index(p) + 1
    j = nonprimes.index(B) + 1
    assert prime_sums[i] == target == nonprime_sums[j]
    assert sum(n <= p for n in genuine) == i
    D = floor_fifth_root(p**3)
    R = 12
    first, last = primes[i-R-1], primes[i+R-1]
    assert all((n in genuine) == (n in modified) for n in range(first, last + 1))

    rows = []
    lower_left = lower_right = B
    for r in range(-R, R + 1):
        mass = prime_sums[i+r]
        u = (isqrt(8*mass + 1) - 1) // 2
        lower = bisect_left(nonprime_sums, mass)
        e_t = min(mass - triangular(u), triangular(u+1) - mass)
        e_c = min(mass - nonprime_sums[lower-1], nonprime_sums[lower] - mass)
        lower_left = min(lower_left, nonprimes[lower-2])
        lower_right = max(lower_right, nonprimes[lower-1])
        assert (max(e_t, e_c) <= D) == (r == 0)
        rows.append({"rank_offset": r, "prime": primes[i+r-1], "triangular_distance": e_t,
                     "nonprime_distance": e_c})
    assert all((n in genuine) == (n in modified) for n in range(lower_left, lower_right + 1))

    A = Fraction(2*t + 1, 2)
    Q, S = 1, 4
    shifts = sheared_box(p, t, B, R, Q, S)
    assert shifts
    sheared = []
    for stride, tri_shift, nonprime_shift in shifts:
        assert abs(stride*p - A*tri_shift) <= A/Q
        assert abs(stride*p - B*nonprime_shift) <= Fraction(2*B, Q)
        assert abs(A*tri_shift - B*nonprime_shift) <= Fraction(B, Q*S)
        for direction in (-1, 1):
            r, u, v = (direction*n for n in (stride, tri_shift, nonprime_shift))
            T = triangular(t + u)
            C = nonprime_sums[j+v]
            mass = prime_sums[i+r]
            assert abs(T - C) <= Fraction(B, Q*S) + Fraction(u*u, 2) + abs(v)*(abs(v)+1)
            sheared.append({"rank_offset": r, "triangular_shift": u, "nonprime_shift": v,
                            "T_minus_P": T-mass, "C_minus_P": C-mass, "T_minus_C": T-C})
    return {"p": p, "t": t, "B": B, "value": target, "tolerance": D, "prime_word": [first, last],
            "nonprime_word": [lower_left, lower_right], "rank_radius": R,
            "minimum_nonzero_max_distance": min(max(row["triangular_distance"], row["nonprime_distance"])
                                                for row in rows if row["rank_offset"]),
            "ranks": rows, "sheared_controls": {"Q": Q, "S": S, "ranks": sheared}}


if __name__ == "__main__":
    print(json.dumps(replay(), indent=2))
