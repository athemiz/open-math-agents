"""Audit outer-prime symbols using archived exact prefix masses and finite fields."""

import argparse
import json
from math import isqrt
from pathlib import Path


HERE = Path(__file__).resolve().parent
SOURCE = HERE.parent / "duas-fatoracoes-reais" / "transported_witnesses.json"


def primes_through(n):
    primes = []
    for candidate in range(2, n + 1):
        if all(candidate % p for p in primes if p*p <= candidate):
            primes.append(candidate)
    return primes


def character(n, ell):
    residue = pow(n % ell, (ell - 1) // 2, ell)
    return -1 if residue == ell - 1 else residue


def audit_neighbors():
    data = json.loads(SOURCE.read_bytes())
    primes = primes_through(2000)[1:]
    rows = []
    for row in data["records"]:
        if "neighbors" not in row:
            continue
        Y, U = int(row["target"]), int(row["lower_mass"])
        assert Y == row["t"] * (row["t"] + 1) // 2
        assert Y + U == row["B"] * (row["B"] + 1) // 2
        probes = []
        for neighbor in row["neighbors"]:
            shift = -row["p"] if neighbor["lag"] == -1 else neighbor["q"]
            observations = []
            for coordinate, add in enumerate((0, U)):
                predicted = 8*(Y + shift + add) + 1
                observed = 8*(int(neighbor["prime_mass"]) + add) + 1
                product = predicted*observed
                assert product > 0
                square = isqrt(product)**2 == product
                witness = next((
                    ell for ell in primes
                    if character(predicted, ell) * character(observed, ell) == -1
                ), None)
                assert square == (witness is None)
                observations.append({
                    "coordinate": coordinate,
                    "predicted_discriminant": str(predicted),
                    "observed_discriminant": str(observed),
                    "product_square": square,
                    "witness": witness,
                })
            probes.append({"prime": neighbor["q"], "lag": neighbor["lag"], "tests": observations})
        square_count = sum(test["product_square"] for probe in probes for test in probe["tests"])
        assert square_count == (4 if row["B"] == 9 else 0)
        rows.append({"B": row["B"], "t": row["t"], "p": row["p"], "probes": probes})
    assert len(rows) == 20
    return rows


def audit_finite_fields():
    total_checks = 0
    repeated_root_checks = 0
    exact_pattern_checks = 0
    for ell in primes_through(113)[1:]:
        chi = [character(x, ell) for x in range(ell)]
        for c in range(ell):
            squares = sum(chi[x] >= 0 and chi[(x+c) % ell] >= 0 for x in range(ell))
            expected = (ell + 1) // 2 if c == 0 else (
                ell + 1 + chi[c] + chi[-c % ell]
            ) // 4
            assert squares == expected
            exact_pattern_checks += 1
        for a in range(1, ell):
            signs = [chi[x]*chi[(x+a) % ell] for x in range(ell)]
            assert sum(signs) == -1
            assert signs.count(-1) == (ell-1)//2
            for c in range(1, ell):
                quartic = sum(signs[x]*signs[(x+c) % ell] for x in range(ell))
                if c in (a, -a % ell):
                    assert -2 <= quartic <= 0
                    repeated_root_checks += 1
                else:
                    assert quartic**2 <= 9*ell
                conflicts = sum(
                    signs[x] == -1 or signs[(x+c) % ell] == -1 for x in range(ell)
                )
                four_times_difference = 3*ell + 2 - quartic - 4*conflicts
                assert 0 <= four_times_difference <= 16
                total_checks += 1
    return {
        "translated_sign_pair_checks": total_checks,
        "quartics_with_repeated_root": repeated_root_checks,
        "square_intersection_counts": exact_pattern_checks,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    data = {"finite_fields": audit_finite_fields(), "genuine_probes": audit_neighbors()}
    report = json.dumps(data, indent=2) + "\n"
    if args.out:
        args.out.write_text(report, encoding="utf-8", newline="\n")
    print(report, end="")
