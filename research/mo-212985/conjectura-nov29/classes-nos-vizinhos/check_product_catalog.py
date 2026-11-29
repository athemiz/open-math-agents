"""Enumerate all integral square products at the archived lower cutoffs."""

import argparse
from bisect import bisect_left, bisect_right
from collections import Counter
from fractions import Fraction
import json
from math import isqrt
from pathlib import Path
from random import Random


HERE = Path(__file__).resolve().parent
CATALOG = HERE.parents[1] / "cobertura_36t.json"
WITNESSES = HERE.parent / "duas-fatoracoes-reais" / "transported_witnesses.json"


def read(path):
    return json.loads(path.read_text(encoding="utf-8"))


def sieve(limit):
    flags = bytearray(b"\1") * (limit + 1)
    flags[:2] = b"\0\0"
    for q in range(2, isqrt(limit) + 1):
        if flags[q]:
            flags[q * q : limit + 1 : q] = b"\0" * ((limit - q * q) // q + 1)
    return [q for q, flag in enumerate(flags) if flag]


def factor(value, base):
    factors = Counter()
    for q in base:
        if q * q > value:
            break
        while value % q == 0:
            factors[q] += 1
            value //= q
    if value > 1:
        factors[value] += 1
    return factors


def is_prime(value, base):
    if value < 2:
        return False
    for q in base:
        if q * q > value:
            return True
        if value % q == 0:
            return False
    return True


def is_square_product(U, value):
    product = (8 * value + 1) * (8 * (value + U) + 1)
    return isqrt(product) ** 2 == product


def square_masses(U, factors):
    """Return the sorted list (S, odd divisor) for positive U."""
    assert U > 0
    divisors = [1]
    for q, exponent in sorted(factors.items()):
        if q != 2:
            divisors = [d * q**e for e in range(2 * exponent + 1) for d in divisors]
    product = (2 * U) ** 2
    solutions = []
    for divisor in divisors:
        if divisor % 8 != 1:
            continue
        value, remainder = divmod(divisor + product // divisor - 4 * U - 1, 8)
        assert remainder == 0 and 0 <= value <= U * (U - 1) // 2
        assert is_square_product(U, value)
        solutions.append((value, divisor))
    solutions.sort()
    assert len({value for value, _ in solutions}) == len(solutions)
    return solutions


def interval(solutions, masses, low, high):
    return [
        str(value) for value, _ in solutions[bisect_left(masses, low) : bisect_right(masses, high)]
    ]


def neighbor(solution):
    return {"mass": str(solution[0]), "odd_divisor": str(solution[1])} if solution else None


def checks(base):
    exhaustive = 0
    for U in range(101):
        solutions = (
            {value for value, _ in square_masses(U, factor(U, base))} if U else set()
        )
        for value in range(U * (U - 1) // 2 + 5):
            assert is_square_product(U, value) == (not U or value in solutions)
            exhaustive += 1
    rng = Random(212985)
    samples = 0
    for _ in range(192):
        U = rng.randrange(1, 10**9)
        solutions = {value for value, _ in square_masses(U, factor(U, base))}
        control = rng.choice(sorted(solutions))
        values = [rng.randrange(0, U * U) for _ in range(24)]
        values.extend(range(max(0, control - 2), control + 3))
        for value in values:
            assert is_square_product(U, value) == (value in solutions)
            samples += 1
    return {"exhaustive_controls": exhaustive, "random_controls": samples}


def certify(catalog, witnesses, base):
    by_cutoff = {item["B"]: item for item in witnesses}
    assert len(catalog) == len(by_cutoff) == 21
    records = []
    for item in catalog:
        B, t, p = (item[key] for key in ("Endpoint", "Index", "UpperPrime"))
        row = by_cutoff[B]
        assert (row["t"], row["p"]) == (t, p)
        Y = t * (t + 1) // 2
        U = B * (B + 1) // 2 - Y
        previous = Y - item["Below"]
        current = Y + item["Above"]
        assert Y == int(item["Sum"]) and previous < Y <= current and current - previous == p
        if U:
            assert U == int(row["lower_mass"]) and Y == int(row["target"])
            previous_row, following_row = sorted(row["neighbors"], key=lambda q: q["lag"])
            assert (previous_row["lag"], following_row["lag"]) == (-1, 1)
            p_previous, p_following = previous_row["q"], following_row["q"]
            following = current + p_following
            assert previous == int(previous_row["prime_mass"])
            assert following == int(following_row["prime_mass"])
        else:
            assert (B, t, p, Y, previous, current) == (1, 1, 2, 1, 0, 2)
            p_previous, p_following, following = 0, 3, 5

        for prime in (p_previous, p, p_following):
            assert prime == 0 or is_prime(prime, base)
        for low, high in ((p_previous, p), (p, p_following)):
            assert not any(is_prime(n, base) for n in range(low + 1, high))

        record = {
            "B": B,
            "t": t,
            "target": str(Y),
            "U": str(U),
            "prime_endpoints": [p_previous, p, p_following],
            "prime_masses": [str(s) for s in (previous, current, following)],
            "square_at_prime_masses": [is_square_product(U, s) for s in (previous, current, following)],
        }
        if U:
            h, J = B - t, B + t + 1
            h_factors, J_factors = factor(h, base), factor(J, base)
            factors = h_factors + J_factors
            assert h * J == 2 * U and factors[2] >= 1
            factors[2] -= 1
            solutions = square_masses(U, factors)
            masses = [value for value, _ in solutions]
            center = bisect_left(masses, Y)
            assert solutions[center] == (Y, (h if h % 2 else J) ** 2)
            record.update({
                "h_factors": sorted([q, e] for q, e in h_factors.items()),
                "J_factors": sorted([q, e] for q, e in J_factors.items()),
                "solution_count": len(solutions),
                "nearest_below": neighbor(solutions[center - 1]) if center else None,
                "target_witness": neighbor(solutions[center]),
                "nearest_above": neighbor(solutions[center + 1]) if center + 1 < len(solutions) else None,
                "canonical_jump_solutions": interval(solutions, masses, previous + 1, current),
                "closed_neighbor_span_solutions": interval(solutions, masses, previous, following),
            })
        else:
            record.update({
                "solution_count": "all nonnegative integers",
                "nearest_below": {"mass": str(Y - 1), "odd_divisor": None},
                "target_witness": {"mass": str(Y), "odd_divisor": None},
                "nearest_above": {"mass": str(Y + 1), "odd_divisor": None},
                "canonical_jump_solutions": [str(s) for s in range(previous + 1, current + 1)],
                "closed_neighbor_span_solutions": [str(s) for s in range(previous, following + 1)],
            })
        records.append(record)
    return records


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--catalog", type=Path, default=CATALOG)
    parser.add_argument("--witnesses", type=Path, default=WITNESSES)
    parser.add_argument("--out", type=Path, default=HERE / "product_catalog.json")
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    catalog = read(args.catalog)["all_triangular_nonprime_pairs"]
    witnesses = read(args.witnesses)["records"]
    maximum_prime = max(q["q"] for row in witnesses for q in row.get("neighbors", []))
    base = sieve(isqrt(maximum_prime))
    records = certify(catalog, witnesses, base)
    positive_rows = [row for row in records if int(row["U"]) > 0]
    nearest_ratios = [
        Fraction(abs(int(row[key]["mass"]) - int(row["target"])), row["prime_endpoints"][1])
        for row in positive_rows
        for key in ("nearest_below", "nearest_above")
        if row[key] is not None
    ]
    result = {
        **checks(base),
        "catalog_rows": len(records),
        "positive_U_solutions_enumerated": sum(row["solution_count"] for row in positive_rows),
        "semiprime_lower_cutoffs": [
            row["B"] for row in positive_rows
            if sum(e for _, e in row["h_factors"] + row["J_factors"]) == 3
        ],
        "least_distance_to_another_square_product_in_prime_jumps": str(min(nearest_ratios)),
        "canonical_jump_exceptions": [
            row["B"] for row in records if row["canonical_jump_solutions"] != [row["target"]]
        ],
        "closed_neighbor_span_exceptions": [
            row["B"] for row in records if row["closed_neighbor_span_solutions"] != [row["target"]]
        ],
        "upper_canonical_square_products": [
            row["B"] for row in records if row["square_at_prime_masses"][1]
        ],
        "records": records,
    }
    if args.write:
        args.out.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    else:
        assert result == read(args.out)
    print(json.dumps({key: value for key, value in result.items() if key != "records"}, indent=2))


if __name__ == "__main__":
    main()
