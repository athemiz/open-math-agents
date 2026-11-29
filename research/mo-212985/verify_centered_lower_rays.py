"""Check the finite data and rational constants for centered lower rays."""

from argparse import ArgumentParser
from fractions import Fraction
from itertools import pairwise
from math import factorial, isqrt
from pathlib import Path
from subprocess import check_output
import json


OLD_CUT = 36_000_000_000_000
CUT = 36_200_000_000_000
ANALYTIC_CUT = 10**9


def read(path):
    return json.loads(path.read_text(encoding="utf-8"))


def triangular(x):
    return x * (x + 1) // 2


def is_nonprime(x):
    return x == 1 or any(x % d == 0 for d in range(2, isqrt(x) + 1))


def prime_sum(program, x, method):
    return int(check_output([str(program), str(x), method, "-t1"], text=True))


def verify(directory, primesum):
    old = read(directory / "cobertura_36t.json")
    extension = read(directory / "coverage_to_36200b.json")
    segments = old["continuous_segments"]
    assert segments[0]["start_exclusive"] == 0
    assert segments[-1]["end_inclusive"] == OLD_CUT
    assert all(left["end_inclusive"] == right["start_exclusive"]
               for left, right in pairwise(segments))
    cuts = [row["cut"] for row in extension["anchors"]]
    assert cuts == [OLD_CUT, 36_013_486_637_056, 36_100_000_000_000, CUT]
    assert extension["continuous_lower_cut"] == CUT
    assert extension["lower_pairs"] == 21
    assert len(extension["intervals"]) == len(cuts) - 1
    for (left, right), interval in zip(pairwise(cuts), extension["intervals"]):
        assert interval["positions"] == right - left
        assert interval["primes"] + interval["nonprimes"] == right - left
        assert interval["triangular_hits"] == []

    # Bound e using terms through n=5 and a geometric majorant for its tail.
    partial = sum(Fraction(1, factorial(n)) for n in range(6))
    e_upper = Fraction(68, 25)
    assert Fraction(5, 2) < partial < partial + Fraction(7, 4320) < e_upper
    assert e_upper**20 < ANALYTIC_CUT
    assert e_upper**31 < OLD_CUT
    assert Fraction(5, 2)**20 > 2000 * 20**3

    def envelope(log_x):
        inv = 1 / log_x
        return inv + Fraction(3, 5) * inv**2

    inv20 = Fraction(1, 20)
    axler_upper = Fraction(53, 40)
    assert Fraction(1, 2) + inv20 / 2 + axler_upper * inv20**2 < Fraction(3, 5)
    assert 1 + inv20 / 2 + inv20**2 / 2 + Fraction(3, 10) * inv20**3 < 2
    delta = Fraction(103, 100)
    assert delta / (1 + delta * inv20**3) > axler_upper - Fraction(299, 1000)
    assert delta / (1 - delta * inv20**2) < Fraction(26, 25)
    assert 1866 < 2 * 31**2 / delta < 1867

    q_by_cut = {}
    rows = old["all_triangular_nonprime_pairs"]
    assert len(rows) == 21
    for row in rows:
        cut, index, value = row["Endpoint"], row["Index"], int(row["Sum"])
        assert 1 <= index <= cut <= OLD_CUT and is_nonprime(cut)
        assert value == triangular(index)
        prime_total = triangular(cut) - value
        if primesum is not None:
            assert prime_total == prime_sum(primesum, cut, "--deleglise_rivat")
            assert prime_total == prime_sum(primesum, cut, "--lmo")
        assert cut not in q_by_cut
        q_by_cut[cut] = Fraction(8 * prime_total, (2 * cut + 1)**2)

    assert len(set(q_by_cut.values())) == 21
    assert q_by_cut.pop(1) == 0
    assert min(q_by_cut.values()) > envelope(Fraction(31))
    cut = min(q_by_cut, key=q_by_cut.get)
    print(f"21 distinct directions through {CUT}; smallest positive Q = {q_by_cut[cut]} at B={cut}")
    print("Every surviving rational dilation has odd denominator at least 1867.")
    if primesum is not None:
        print("Confirmed all 21 prefix sums by Deléglise–Rivat and Lagarias–Miller–Odlyzko.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable the verification assertions")
    cli = ArgumentParser(description=__doc__)
    directory = Path(__file__).resolve().parent
    if not all((directory / name).is_file()
               for name in ("coverage_to_36200b.json", "cobertura_36t.json")):
        directory = directory.parent / "outputs"
    cli.add_argument("--data", type=Path, default=directory)
    cli.add_argument("--primesum", type=Path, help="Optionally check each recorded prime sum in two modes")
    args = cli.parse_args()
    verify(args.data, args.primesum.resolve() if args.primesum else None)
