"""Check the two actual tails at fixed, previously recorded lower endpoints."""

import argparse
import json
import math
from fractions import Fraction
from functools import cache
from pathlib import Path
from subprocess import check_output


def check_constants():
    f = Fraction
    assert f(1, 2) + f(1, 56) + f(1325, 1000 * 28**2) < f(52, 100)
    assert f(1, 10) - f(13975, 10000 * 28) - f(9625, 10000 * 28**2) - f(1815, 10000 * 28**3) > 0
    assert f(55, 100) + f(884, 1000 * 28) + f(55, 100) * f(2334, 1000 * 28**2) < f(585, 1000)
    assert f(2296, 10000) - f(1084, 10000 * 28) - f(52, 100) * f(120, 28**4) > f(225, 1000)
    assert f(25, 100) + f(1, 56) + f(1325, 1000 * 28**2) < f(27, 100)
    assert f(582, 1000) - f(1418, 1000 * 28) - f(2_947_556, 1_000_000 * 28**2) > 0
    assert f(3, 2) + f(5, 28) - f(56, 37) < f(1, 6)
    assert (1 + f(1, 6 * 28)) * f(120, 28**4) + f(1, 6) < f(18, 100)
    assert f(775, 1000) + f(2334, 1000 * 28) < f(86, 100)
    assert f(1) + f(18, 100 * 28) < f(101, 100)**2
    assert f(148, 100) * f(52, 100) < 5
    assert f(148, 100) / f(1062, 1000)**2 > f(131, 100)
    assert (2 * f(86, 100) * f(101, 100) / f(35, 100))**2 < 28
    for m, bound in ((28, f(334, 100)), (31, f(344, 100))):
        assert sum(bound**n / math.factorial(n) for n in range(12)) > m
    assert f(28) / (f(334, 200) - f(64, 100)) > 27
    assert f(28) / (f(334, 200) - f(99, 100)) > 41
    assert f(31) / (f(344, 200) - f(64, 100)) > 28
    assert f(31) / (f(344, 200) - f(99, 100)) > 42
    assert f(1) / f(86, 100)**2 > f(27, 20)
    assert f(27, 20) * 31**3 > 200**2
    assert f(86, 100)**2 * f(1062, 1000) * f(9, 8)**2 < 1
    assert f(9, 8)**2 * 31**3 > 194**2
    assert f(1062, 1000) * f(1001, 1000) < f(104, 100)**2
    assert f(99, 100)**2 * (1 + f(52, 100 * 28)) < 1
    assert f(97, 100)**2 * f(1062, 1000) < 1
    assert f(104, 100)**2 / 28 < f(20, 100)**2
    assert f(1155, 1000)**2 > f(101, 100)**2 * (1 + f(7, 10 * 28))
    assert f(3, 2) * (1 + f(55, 100 * 28)) < f(153, 100)
    assert f(47, 100)**2 * f(208, 100)**2 * (1 + f(7, 10 * 28)) < 1
    assert f(101, 100)**2 / 28 < f(20, 100)**2
    assert f(63, 100)**2 * f(156, 100)**2 * (1 + f(7, 10 * 28)) < 1
    assert f(202, 100)**2 / 28 < f(39, 100)**2
    assert (1 - f(1, 28)) / (2 * (1 + f(7, 10 * 28))) > f(46, 100)
    assert f(225, 10000) / f(46, 100) < f(1, 20)
    assert f(151, 100) / f(99, 100) < f(153, 100) < f(5, 3)
    assert f(68, 25)**31 < 3 * 10**13
    assert triangle(3 * 10**13) < 630_386_234_177_496_617_696_922_238


def triangle(n):
    return n * (n + 1) // 2


def exact_integer(executable, n, algorithm):
    return int(check_output([str(executable), str(n), algorithm, "--threads=1"], text=True))


def verify(report, primesum, primecount):
    @cache
    def summed(n):
        values = [exact_integer(primesum, n, mode) for mode in ("--deleglise_rivat", "--lmo")]
        if values[0] != values[1]:
            raise RuntimeError(f"DR and LMO disagree on P({n})")
        return values[0]

    @cache
    def counted(n):
        values = [exact_integer(primecount, n, mode) for mode in ("--deleglise-rivat", "--gourdon")]
        if values[0] != values[1]:
            raise RuntimeError(f"DR and Gourdon disagree on pi({n})")
        return values[0]

    existing = [row for row in report["all_triangular_nonprime_pairs"] if row["Index"] > 1]
    chosen = [existing[index] for index in (0, 1, 2, 5, 10, -2, -1)]
    tests = []
    for row in chosen:
        t, b, p = (row[key] for key in ("Index", "Endpoint", "UpperPrime"))
        value = triangle(t)
        upper = summed(p)
        if triangle(b) - summed(b) != value or not upper - p < value <= upper:
            raise RuntimeError(f"invalid recorded bracket at t={t}")
        a, b_count, total_count = (counted(n) for n in (t, b, p))
        if counted(p - 1) + 1 != total_count:
            raise RuntimeError(f"the upper cut {p} is not prime")
        q = exact_integer(primecount, total_count - 1, "--nth-prime")
        if not t <= q < p or counted(q) + 1 != total_count or counted(q - 1) + 1 != counted(q):
            raise RuntimeError(f"invalid prime preceding {p}")

        d = b - t
        h = d - (b_count - a)
        k = total_count - a
        pivot_prime = summed(t)
        pivot_nonprime = value - pivot_prime
        lower_mass = triangle(b) - summed(b) - pivot_nonprime
        upper_mass = upper - pivot_prime
        if lower_mass != pivot_prime or upper_mass - pivot_nonprime != upper - value:
            raise RuntimeError("the tail identities do not match the prefix sums")
        square = (k + 2 * h)**2
        budget = 2 * t * h
        e = budget - square
        e0 = budget - total_count**2
        previous_e = budget - (k - 1 + 2 * h)**2
        if previous_e - e != 2 * (k + 2 * h) - 1:
            raise RuntimeError("incorrect first difference for the tail-count form")
        l = math.log(t)
        tests.append({
            "t": t, "B": b, "p": p, "p_before": q, "upper_excess": upper - value,
            "P_t": pivot_prime, "C_t": pivot_nonprime, "lower_tail_sum": lower_mass,
            "upper_tail_sum": upper_mass, "a": a, "h": h, "k": k, "d": d,
            "E_0": e0, "E": e, "E_before": previous_e, "gcd_h_k": math.gcd(h, k),
            "denominator_E_0": budget // math.gcd(budget, total_count**2),
            "denominator_E": budget // math.gcd(budget, square),
            "joint_denominator": budget // math.gcd(budget, total_count**2, square),
            "denominator_W_over_J": total_count // math.gcd(total_count, k + 2 * h),
            "E_over_2hd": e / (2 * h * d),
            "expansion_E_over_2hd": math.log(l) - 2.5 + 3 / math.sqrt(l),
            "one_prime_step_over_2hd": (previous_e - e) / (2 * h * d),
        })
    return {"prime_sum_algorithms": ["Deleglise-Rivat", "Lagarias-Miller-Odlyzko"],
            "prime_count_algorithms": ["Deleglise-Rivat", "Gourdon"], "controls": tests}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", type=Path, required=True)
    parser.add_argument("--primesum", type=Path, required=True)
    parser.add_argument("--primecount", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    check_constants()
    data = verify(json.loads(args.record.read_bytes()), args.primesum, args.primecount)
    args.out.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
    print(f"Checked {len(data['controls'])} actual tail pairs and their preceding upper primes.")
