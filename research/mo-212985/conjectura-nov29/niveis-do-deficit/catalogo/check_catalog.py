"""Recompute the deficit norm at the twenty catalogued triangular lower prefixes."""

import argparse
import json
from math import isqrt
from pathlib import Path
import subprocess


HERE = Path(__file__).resolve().parent
WORK = HERE.parents[2]
METHODS = ("--deleglise_rivat", "--lmo")


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def prime_divisors_up_to(limit):
    marked = bytearray(limit + 1)
    for q in range(2, isqrt(limit) + 1):
        if not marked[q]:
            marked[q*q::q] = b"\x01" * (1 + (limit - q*q) // q)
    return [q for q in range(2, limit + 1) if not marked[q]]


def least_factor(n, primes):
    for q in primes:
        if q*q > n:
            break
        if n % q == 0:
            return q
    return n


def verified_sum(executable, endpoint, threads):
    values = [int(subprocess.check_output(
        [executable, str(endpoint), method, f"-t{threads}"], text=True).strip())
        for method in METHODS]
    require(values[0] == values[1], f"Prime-sum algorithms disagree through {endpoint}.")
    return values[0]


def build(options):
    input_rows = json.loads(options.catalog.read_text(encoding="utf-8-sig"))[
        "all_triangular_nonprime_pairs"]
    unit = [row for row in input_rows if int(row["Sum"]) == 1]
    require(len(unit) == 1 and unit[0]["Endpoint"] == 1 and unit[0]["Index"] == 1,
            "The separate unit-target control is missing or changed.")
    candidates = [row for row in input_rows if int(row["Sum"]) > 1]
    require(len(candidates) == 20, "Expected twenty lower targets above one.")
    largest = max(max(row["UpperPrime"], row["Endpoint"]) for row in candidates)
    primes = prime_divisors_up_to(isqrt(largest))

    rows = []
    previous_cut = 1
    for row in candidates:
        B, t, p = (row[label] for label in ("Endpoint", "Index", "UpperPrime"))
        target = t * (t + 1) // 2
        require(previous_cut < B and 0 < t < B < p, f"Invalid endpoint order at B={B}.")
        previous_cut = B
        require(target == int(row["Sum"]), f"Invalid triangular mass at B={B}.")
        factor_B = least_factor(B, primes)
        require(1 < factor_B < B, f"B={B} is prime.")
        require(least_factor(p, primes) == p, f"p={p} is composite.")
        prime_B = verified_sum(options.primesum, B, options.threads)
        prime_p = verified_sum(options.primesum, p, options.threads)
        prime_previous = prime_p - p
        require(B * (B + 1) // 2 - prime_B == target, f"Not a lower hit at B={B}.")
        require(prime_previous < target <= prime_p, f"The upper cut is not minimal at p={p}.")
        excess = prime_p - target
        require(excess == int(row["Above"]) and target - prime_previous == int(row["Below"]),
                f"Catalog brackets disagree at B={B}.")
        conjugate_gap = B * (2*B - 1 - 2*t)
        product = excess * (excess - conjugate_gap)
        conjugate_index = 2*B - 1 - t
        conjugate_mass = conjugate_index * (conjugate_index + 1) // 2
        require(product == (prime_p - target) * (prime_p - conjugate_mass),
                f"The conjugate factor has the wrong mass at B={B}.")
        residue = product % p
        conjugate_residue = (excess - conjugate_gap) % p
        require(residue == (excess % p) * conjugate_residue % p,
                f"Product of the two modular factors disagrees at B={B}.")
        rows.append({"B": B, "t": t, "p": p, "B_least_factor": factor_B,
                     "target": str(target), "P_B": str(prime_B), "P_p": str(prime_p),
                     "preceding_prime_sum": str(prime_previous), "E": excess,
                     "conjugate_gap": str(conjugate_gap), "product": str(product),
                     "conjugate_factor_mod_p": conjugate_residue, "product_mod_p": residue})

    exact = [row["B"] for row in rows if row["E"] == 0]
    false_survivors = [row["B"] for row in rows if row["E"] and row["product_mod_p"] == 0]
    require(exact == [9] and rows[0]["target"] == "28", "The known witness changed.")
    return {"checked": len(rows), "unit_target_excluded": 1,
            "algorithms_agree_on_prime_sums": 2 * len(rows),
            "exact_B": exact, "false_survivors_B": false_survivors, "rows": rows}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    bundled = WORK / "primesum-1.8" / "primesum.exe"
    parser.add_argument("--primesum", default=str(bundled) if bundled.is_file() else "primesum")
    parser.add_argument("--catalog", type=Path, default=WORK / "cobertura_36t.json")
    parser.add_argument("--report", type=Path, default=HERE / "catalog.json")
    parser.add_argument("--threads", type=int, default=4)
    parser.add_argument("--write", action="store_true")
    options = parser.parse_args()
    result = build(options)
    if options.write:
        options.report.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    else:
        require(result == json.loads(options.report.read_text(encoding="utf-8-sig")),
                "The fresh computation differs from the saved report.")
    print(json.dumps({key: value for key, value in result.items() if key != "rows"}))
