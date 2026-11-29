"""Replay exact interpolated ranks and radical bounds for the dilation note."""

import argparse
from bisect import bisect_left
from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import accumulate
import json
from math import isqrt
from pathlib import Path
import subprocess


HERE = Path(__file__).resolve().parent
RESEARCH = HERE.parent


def read(path):
    return json.loads(path.read_text(encoding="utf-8-sig"))


def primes_to(limit):
    crossed = bytearray(limit + 1)
    for p in range(2, isqrt(limit) + 1):
        if not crossed[p]:
            crossed[p*p::p] = b"\x01" * (1 + (limit - p*p) // p)
    return {x for x in range(2, limit + 1) if not crossed[x]}


def interpolated_rank(y, terms, sums):
    k = bisect_left(sums, y)
    assert k and k < len(sums)
    return k + Fraction(y - sums[k], terms[k-1])


def small_controls():
    prime_set = primes_to(10_000)
    terms_p = sorted(prime_set)
    terms_c = [x for x in range(1, 10_001) if x not in prime_set]
    sums_p = list(accumulate(terms_p, initial=0))
    sums_c = list(accumulate(terms_c, initial=0))
    assert interpolated_rank(28, terms_p, sums_p) == interpolated_rank(28, terms_c, sums_c) == 5
    for m in [3, 5, 25, 101]:
        A = 15*m
        y = (A*A - 1) // 8
        i = interpolated_rank(y, terms_p, sums_p)
        j = interpolated_rank(y, terms_c, sums_c)
        up, down = 5*m - i, j - 5*m
        assert up > 0 and down > 0
        assert up/down == (A - 3*i)/(3*j - A)
        yield {"m": m, "target": y, "i": str(i), "j": str(j), "corrections": [str(up), str(down)]}


def decimal_string(value, digits=22):
    with localcontext() as context:
        context.prec = digits
        return str(Decimal(value.numerator) / Decimal(value.denominator))


def enclose(y, i, j):
    z = 8*y + 1
    assert z < (3*j)**2 and (3*i)**2 < z
    assert 25*z > (6*i + 9*j)**2 and z < (i + 2*j)**2
    scale = 10**50
    root = isqrt(z * scale**2)
    lower, upper = Fraction(root, scale), Fraction(root + 1, scale)
    assert 3*j > upper and j > i
    return (lower - 3*i)/(3*j - lower), (upper - 3*i)/(3*j - upper)


def primecount(executable, cutoff):
    return {method: int(subprocess.check_output(
        [executable, str(cutoff), method, "-t2"], text=True))
        for method in ("--gourdon", "--deleglise-rivat")}


def high_controls(executable):
    first = read(RESEARCH / "contraexemplo" / "upper_from_previous_result.json")
    second = read(RESEARCH / "novo-fronte" / "certificate.json")
    bracket = second["prime_prefix_bracket"]
    first_cutoff = first["first_upper"]
    recorded_count = 7959074255230
    first_counts = (primecount(executable, first_cutoff) if executable else
                    dict.fromkeys(("--gourdon", "--deleglise-rivat"), recorded_count))
    assert set(first_counts.values()) == {recorded_count}
    assert first["direct_prime_sums_deleglise_rivat"] == first["direct_prime_sums_lmo"]
    assert len({tuple(values) for values in bracket["direct_sums"].values()}) == 1
    second_counts = {method: values[-1] for method, values in bracket["direct_prime_counts"].items()}
    assert len(set(second_counts.values())) == 1
    cases = [
        (first["cut"], first_cutoff, int(first["nonprime_value"]),
         int(first["first_sum_above"]), first["direct_prime_counts"], first_counts),
        (second["interval"][1], bracket["terminal_prime"], int(second["final_nonprime_sum"]),
         int(bracket["sum_at_terminal_prime"]),
         second["direct_prime_counts"][str(second["interval"][1])], second_counts),
    ]
    prev_upper = Fraction(0)
    rows = []
    for B, p, y, Y, pi_B, pi_p in cases:
        assert len(set(pi_B.values())) == 1 and len(set(pi_p.values())) == 1
        assert Y-p < y <= Y and B % 2 == 0
        j = B - next(iter(pi_B.values()))
        i = Fraction(next(iter(pi_p.values()))) - Fraction(Y-y, p)
        lower, upper = enclose(y, i, j)
        assert prev_upper < lower
        prev_upper = upper
        rows.append({"B": B, "p": p, "y": str(y), "i": str(i), "j": j,
                     "R_decimal": decimal_string(lower), "prime_rank": next(iter(pi_p.values()))})

    B, p, y, Y, *_ = cases[-1]
    assert Y-p < y-1
    before = enclose(y-1, i-Fraction(1, p), j-Fraction(1, B))
    after = enclose(y, i, j)
    assert before[1] < after[0]
    return {"anchors": rows, "unit_mass_step_at_larger_anchor": {
        "difference_lower_scaled_1e36": int((after[0] - before[1]) * 10**36),
        "difference_upper_scaled_1e36": int((after[1] - before[0]) * 10**36) + 1,
    }}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--primecount", type=Path)
    args = parser.parse_args()
    print(json.dumps({"integer_dilations_of_28": list(small_controls()),
                      **high_controls(args.primecount)}, indent=2))
