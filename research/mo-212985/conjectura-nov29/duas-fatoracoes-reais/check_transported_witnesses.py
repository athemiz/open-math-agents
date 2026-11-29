"""Check prime-modulus witnesses transported from both actual cutoffs."""

import argparse
import json
from math import isqrt
from pathlib import Path
import runpy


HERE = Path(__file__).resolve().parent
WORK = HERE.parents[1]
PREVIOUS = runpy.run_path(str(HERE.parent / "testemunhas-de-um-prefixo" / "verify.py"))
sieve_primes = PREVIOUS["sieve_primes"]
prime_window = PREVIOUS["prime_window"]
direct_sum = PREVIOUS["direct_sum"]
require = PREVIOUS["require"]
read = PREVIOUS["read"]
DR, LMO = PREVIOUS["DR"], PREVIOUS["LMO"]


def predicted_tests(b, t, lower_mass, target, neighbor_mass):
    total = b * (b + 1) // 2
    return (
        ("target", target, neighbor_mass),
        ("lower_prime_mass", lower_mass, neighbor_mass - total),
        ("triangular_center", (2*t + 1)**2, 8*neighbor_mass + 1),
        ("lower_index", total, neighbor_mass + lower_mass),
        ("lower_center", (2*b + 1)**2, 8*(neighbor_mass + lower_mass) + 1),
    )


def distinct_factors(n, base):
    for prime in base:
        if prime * prime > n:
            break
        if n % prime == 0:
            yield prime
            while n % prime == 0:
                n //= prime
    if n > 1:
        yield n


def nonzero_lower_index_test(b, lower_mass, target, neighbors, factors):
    total = b * (b + 1) // 2
    tests = []
    for neighbor in neighbors:
        value = int(neighbor["prime_mass"])
        signed_interval = neighbor["lag"] * neighbor["interval_sum"]
        for prime in factors:
            if total % prime:
                continue
            observed = (value + lower_mass) % prime
            expected = signed_interval % prime
            require((observed-expected) % prime == (value-signed_interval-target) % prime,
                    f"Wrong shifted residue at B={b}, q={neighbor['q']}, prime={prime}")
            if observed > 0 and expected > 0 and observed != expected:
                tests.append({
                    "lag": neighbor["lag"], "modulus": prime,
                    "observed": observed, "expected_at_hit": expected,
                })
                break
    return tests


def scan_row(row, base, exe):
    b, t, p = (row[key] for key in ("Endpoint", "Index", "UpperPrime"))
    target = t * (t + 1) // 2
    lower_mass = direct_sum(exe, DR, b, 2)
    require(target == int(row["Sum"]), f"Incorrect target at B={b}")
    require(2*lower_mass == (b-t) * (b+t+1), f"Incorrect lower mass at B={b}")
    require(b == 1 or any(b % r == 0 for r in base if r*r <= b),
            f"Lower cutoff B={b} is prime")
    if target == 1:
        return {"B": b, "t": t, "p": p, "status": "unit target"}

    require(base[-1]**2 >= 2*b+1, f"Trial-divisor sieve ends too early at B={b}")
    linear_factors = {
        "target": (t, t+1),
        "lower_prime_mass": (b-t, b+t+1),
        "triangular_center": (2*t+1,),
        "lower_index": (b, b+1),
        "lower_center": (2*b+1,),
    }
    test_primes = {
        method: sorted({prime for n in factors for prime in distinct_factors(n, base)})
        for method, factors in linear_factors.items()
    }
    primes, center = prime_window(p, base, 1, 2048)
    candidates = []
    neighbors = []
    for lag in (-1, 1):
        q = primes[center + lag]
        delta = p if lag == -1 else q
        value = direct_sum(exe, DR, q, 2)
        if lag == -1:
            require(value < target <= value + p, f"p={p} is not canonical")
        neighbors.append({"lag": lag, "q": q, "interval_sum": delta, "prime_mass": str(value)})
        for method, modulus_product, expression in predicted_tests(b, t, lower_mass, target, value):
            for prime in test_primes[method]:
                if modulus_product % prime or expression % prime or delta % prime == 0:
                    continue
                require((value-target) % prime == 0 and delta % prime != 0,
                        f"Wrong residue transported at B={b}, q={q}, prime={prime}")
                candidates.append({
                    "lag": lag, "modulus": prime, "method": method,
                    "factorized_integer": str(modulus_product),
                    "predicted_residue": target % prime,
                    "neighbor_residue": value % prime,
                    "interval_residue": delta % prime,
                })

    if target == 28:
        require(not candidates, "Unexpected rejection at 28")
    record = {
        "B": b, "t": t, "p": p, "target": str(target),
        "lower_mass": str(lower_mass), "neighbors": neighbors,
        "nonzero_lower_index_tests": nonzero_lower_index_test(
            b, lower_mass, target, neighbors, test_primes["lower_index"]
        ),
        "witnesses": sorted(candidates, key=lambda item: (
            item["modulus"], item["lag"], item["method"]
        )),
    }
    return record


def audit_second_algorithm(exe, records):
    chosen = [entry for entry in records if entry["B"] in (2923, 2432340)]
    chosen += sorted(records, key=lambda entry: entry["B"])[-3:]
    for entry in chosen:
        lower = direct_sum(exe, LMO, entry["B"], 4)
        require(lower == int(entry["lower_mass"]), f"Lower LMO disagreement at B={entry['B']}")
        for neighbor in entry["neighbors"]:
            upper = direct_sum(exe, LMO, neighbor["q"], 4)
            require(upper == int(neighbor["prime_mass"]), f"Upper LMO disagreement at q={neighbor['q']}")
        entry["verified_with_LMO"] = True
    return len(chosen)


def build(exe, catalog_path):
    catalog = read(catalog_path)["all_triangular_nonprime_pairs"]
    base = sieve_primes(isqrt(max(row["UpperPrime"] for row in catalog) + 2048))
    records = [scan_row(row, base, exe) for row in catalog]
    misses = [row for row in records if row.get("target") not in (None, "28")]
    improved = [
        row["B"] for row in misses
        if row["witnesses"] and all(witness["method"] != "target" for witness in row["witnesses"])
    ]
    require(all(row["witnesses"] for row in misses), "Missing immediate witness")
    require(improved == [2923, 2432340], f"Unexpected set of improved rows: {improved}")
    independent = audit_second_algorithm(exe, records)
    return {
        "lower_cutoffs": len(records),
        "misses_with_a_prime_witness_at_radius_one": len(misses),
        "new_radius_one_witnesses": improved,
        "misses_with_nonzero_residue_obstruction": sum(bool(row["nonzero_lower_index_tests"]) for row in misses),
        "DR_checks": len(records) + 2 * (len(records) - 1),
        "LMO_checks": 3 * independent,
        "records": records,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--primesum", default=str(WORK / "primesum-1.8" / "primesum.exe"))
    parser.add_argument("--catalog", type=Path, default=WORK / "cobertura_36t.json")
    parser.add_argument("--out", type=Path, default=HERE / "transported_witnesses.json")
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    result = build(args.primesum, args.catalog)
    if args.write:
        args.out.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    else:
        require(result == read(args.out), "The rebuilt certificate differs")
    print(json.dumps({key: value for key, value in result.items() if key != "records"}, indent=2))
