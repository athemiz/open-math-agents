"""Check gaps in the ratios of counts at prime/nonprime prefix intersections."""

import argparse
from bisect import bisect_left, bisect_right
import ctypes as ct
from decimal import Decimal, getcontext
from fractions import Fraction
from itertools import accumulate
import json
from math import isqrt
import os
from pathlib import Path
import subprocess


HERE = Path(__file__).resolve().parent
MASK = 2**64 - 1
U = ct.c_uint64


class Point(ct.Structure):
    _fields_ = [(key, U) for key in ("i", "j", "p", "b", "high", "low")] + [("d", ct.c_int64)]

    @classmethod
    def create(cls, i, j, p, b, prime_sum, difference):
        return cls(i, j, p, b, prime_sum >> 64, prime_sum & MASK, difference)

    def record(self):
        prime_sum = self.high * (MASK + 1) + self.low
        return dict(i=self.i, j=self.j, p=self.p, b=self.b, P=prime_sum,
                    C=prime_sum-self.d, difference=self.d)


class Result(ct.Structure):
    _fields_ = [("last", Point)] + [(key, U) for key in (
        "equal", "first_equal_i", "first_equal_j", "closest", "closest_i", "closest_j")]


def walk(library, start, steps, direction):
    result = Result()
    err = library.walk(ct.byref(start), steps, direction, ct.byref(result))
    if err:
        raise ArithmeticError(f"native walk failed with status {err}")
    return result


def direct_checks(library):
    limit = 250_000
    prime = bytearray([1]) * (limit + 1)
    prime[:2] = b"\x00\x00"
    for p in range(2, isqrt(limit) + 1):
        if prime[p]:
            for multiple in range(p*p, limit+1, p):
                prime[multiple] = 0
    primes = [0] + [k for k in range(2, limit+1) if prime[k]]
    others = [0] + [k for k in range(1, limit+1) if not prime[k]]
    upper, lower = list(accumulate(primes)), list(accumulate(others))
    cases = 0
    for i0, length, sign in [(5, 0, 1), (5, 500, 1), (165, 30, -1),
                             (700, 685, -1), (5350, 4000, 1)]:
        for j0 in sorted({bisect_left(lower, upper[i0]), bisect_right(lower, upper[i0])-1}):
            start = Point.create(i0, j0, primes[i0], others[j0], upper[i0], upper[i0]-lower[j0])
            out = walk(library, start, length, sign)
            indices = range(i0, i0+sign*(length+1), sign)
            matches = [(i, bisect_left(lower, upper[i])) for i in indices
                       if lower[bisect_left(lower, upper[i])] == upper[i]]
            assert out.equal == len(matches)
            if matches:
                assert matches[0] == (out.first_equal_i, out.first_equal_j)
            end = i0 + sign*length
            j = bisect_left(lower, upper[end]) if sign > 0 else bisect_right(lower, upper[end])-1
            assert out.last.record() == Point.create(end, j, primes[end], others[j], upper[end],
                                                     upper[end]-lower[j]).record()
            if sign > 0:
                closest = min(min(lower[k]-upper[i], upper[i]-lower[k-1])
                              for i in indices for k in [bisect_left(lower, upper[i])])
                assert out.closest == closest == abs(upper[out.closest_i]-lower[out.closest_j])
                if start.d >= 0:
                    other = gap_walk(library, start, length)
                    assert other.equal == out.equal and other.closest == closest
                    assert other.last.record() == out.last.record()
            cases += 1
    return cases


def load_anchor(path):
    source = json.loads(path.read_text(encoding="utf8"))
    row = source["rows"][0]
    return (source["a"], source["b"],
            Point.create(row["i"], row["j"], row["p"], row["B"], row["P"], row["P_minus_C"]))


def gap_walk(library, start, steps):
    out = Result()
    err = library.gap_walk(ct.byref(start), steps, ct.byref(out))
    if err:
        raise ArithmeticError(f"prime-gap inversion failed with status {err}")
    return out


def test_interval(library, anchor, radius, min_prime_rank, primecount):
    a, b, start = anchor
    left = walk(library, start, radius, -1)
    right = walk(library, start, radius, 1)
    across = walk(library, left.last, 2*radius, 1)
    independent = gap_walk(library, left.last, 2*radius)
    assert (independent.equal, independent.closest, independent.closest_i, independent.closest_j) == (
        across.equal, across.closest, across.closest_i, across.closest_j)
    assert independent.last.record() == across.last.record()
    if left.equal or right.equal or across.equal:
        raise ArithmeticError(f"actual intersection in interval: "
                              f"{[(r.first_equal_i, r.first_equal_j) for r in (left, right, across)]}")
    assert across.last.record() == right.last.record()
    assert left.last.d > 0 > right.last.d
    lower = Fraction(left.last.j+1, left.last.i)
    upper = Fraction(right.last.j-1, right.last.i)
    target = Fraction(a, b)
    assert lower < target < upper
    delta = min(target-lower, upper-target)
    # Below this guard a coarse comparison already puts the ratio well below the gap.
    q = (start.p + a*start.b//b)//2
    direct_counts = {method: int(subprocess.check_output(
        [str(primecount), "-t2", method, str(q)], text=True, timeout=240))
        for method in ("--gourdon", "--deleglise-rivat")}
    k = direct_counts["--gourdon"]
    assert k == direct_counts["--deleglise-rivat"] and min_prime_rank < k < left.last.i
    H = int(k*b*delta)
    J = (a*min_prime_rank-H)*k//(b*min_prime_rank)
    mass_bound = start.d - (start.i-k)*q + (start.j-J)*start.b
    assert 2 <= J <= start.j and mass_bound < 0
    return dict(a=a, b=b, radius=radius, prime_prefixes=2*radius+1,
                scans=["direct rank merge", "quadratic inversion in prime gaps"],
                first=left.last.record(), last=right.last.record(), common_values=across.equal,
                closest=dict(abs_difference=across.closest, i=across.closest_i, j=across.closest_j),
                excluded_closed_interval=[[x.numerator, x.denominator] for x in (lower, upper)],
                minimum_half_width=[delta.numerator, delta.denominator],
                minimum_half_width_decimal=str(Decimal(delta.numerator)/Decimal(delta.denominator)),
                prime_rank_lower_bound=min_prime_rank, excluded_affine_error=H,
                guard=dict(q=q, counts=direct_counts, K=k, J=J, mass_upper_bound=mass_bound))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--library", type=Path, required=True)
    parser.add_argument("--dll-dir", type=Path)
    parser.add_argument("--radius", type=int, default=100_000_000)
    parser.add_argument("--anchor-dir", type=Path, default=HERE.parent/"ranks-proporcionais")
    parser.add_argument("--frontier", type=Path, default=HERE.parent/"novo-fronte"/"certificate.json")
    parser.add_argument("--primecount", type=Path)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--quick", action="store_true")
    options = parser.parse_args()
    if options.dll_dir:
        handle = os.add_dll_directory(str(options.dll_dir.resolve()))
    library = ct.CDLL(str(options.library.resolve()))
    library.walk.argtypes = [ct.POINTER(Point), U, ct.c_int, ct.POINTER(Result)]
    library.walk.restype = ct.c_int
    library.gap_walk.argtypes = [ct.POINTER(Point), U, ct.POINTER(Result)]
    library.gap_walk.restype = ct.c_int
    cases = direct_checks(library)
    print(f"Direct sieve and bisection agree in {cases} tests.", flush=True)
    if options.quick:
        return
    if not options.primecount:
        parser.error("--primecount is required for the full computation")
    if not (0 < options.radius < 10**12):
        raise ValueError("radius must be positive and inside the validated range of the anchors")
    getcontext().prec = 32
    frontier = json.loads(options.frontier.read_text(encoding="utf8"))
    counts = frontier["prime_prefix_bracket"]["direct_prime_counts"]
    assert counts["--deleglise-rivat"] == counts["--gourdon"]
    min_rank = counts["--gourdon"][1]
    records = []
    for filename in ("bracket-17-3.json", "bracket-6.json"):
        record = test_interval(library, load_anchor(options.anchor_dir/filename), options.radius,
                               min_rank, options.primecount.resolve())
        records.append(record)
        print(f'{filename}: {record["prime_prefixes"]} rows, |b*j-a*i| > '
              f'{record["excluded_affine_error"]} for a second triple', flush=True)
    data = dict(small_sieve_cases=cases, gaps=records)
    if options.output:
        options.output.write_text(json.dumps(data, indent=2)+"\n", encoding="utf8")
    else:
        print(json.dumps(data, indent=2))


if __name__ == "__main__":
    main()
