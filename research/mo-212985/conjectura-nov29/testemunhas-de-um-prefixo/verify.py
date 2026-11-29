"""Rebuild the nearest single-neighbor certificates with direct prime sums."""

import argparse
import json
from math import gcd, isqrt
from pathlib import Path
import subprocess


HERE = Path(__file__).resolve().parent
TREE = HERE.parents[1]
DR = "--deleglise_rivat"
LMO = "--lmo"


def read(path):
    return json.loads(path.read_text(encoding="utf-8-sig"))


def require(condition, detail):
    if not condition:
        raise ArithmeticError(detail)


def sieve_primes(limit):
    marked = bytearray(limit + 1)
    marked[:2] = b"\x01\x01"
    for q in range(2, isqrt(limit) + 1):
        if not marked[q]:
            marked[q*q::q] = b"\x01" * ((limit - q*q) // q + 1)
    return [q for q, flag in enumerate(marked) if not flag]


def prime_window(p, base, max_lag, max_width):
    width = 256
    while width <= max_width:
        begin, end = max(2, p - width), p + width
        marked = bytearray(end - begin + 1)
        for q in base:
            if q*q > end:
                break
            first = max(q*q, ((begin+q-1)//q)*q)
            if first <= end:
                marked[first-begin::q] = b"\x01" * ((end-first)//q+1)
        primes = [begin + i for i, bit in enumerate(marked) if not bit]
        require(p in primes, f"The catalog center {p} is composite")
        center = primes.index(p)
        if (begin == 2 or center >= max_lag) and center + max_lag < len(primes):
            return primes, center
        width *= 2
    raise ArithmeticError(f"Insufficient prime neighbors around {p}")


def prime_powers_that_fail(common, interval, base):
    """Keep the least failing power of each prime in an exact gcd."""
    rest = common
    for q in base:
        if q*q > rest:
            break
        if rest % q:
            continue
        power = 1
        while rest % q == 0:
            power *= q
            rest //= q
        if interval % power:
            least_failure = q
            while interval % least_failure == 0:
                least_failure *= q
            yield least_failure, q
    if rest > 1 and interval % rest:
        yield rest, rest


def direct_sum(executable, algorithm, endpoint, threads):
    output = subprocess.check_output(
        [executable, str(endpoint), algorithm, f"-t{threads}"], text=True
    )
    return int(output.strip())


def candidate_key(candidate):
    return (candidate["modulus"] != candidate["base_prime"], candidate["modulus"],
            candidate["lag"], candidate["factor_side"])


def certify_row(row, base, options):
    b, t, p = (row[key] for key in ("Endpoint", "Index", "UpperPrime"))
    target = t * (t + 1) // 2
    require(target == int(row["Sum"]), f"Incorrect triangular target for lower cutoff {b}")
    primes, center = prime_window(p, base, options.search_limit, options.max_width)
    calls = 0
    probes = 0
    factors = (t // gcd(t, 2), (t + 1) // gcd(t + 1, 2))
    require(factors[0] * factors[1] == target and gcd(*factors) == 1,
            f"Invalid factor split for lower cutoff {b}")

    for radius in range(1, options.search_limit + 1):
        candidates = []
        for lag in (-radius, radius):
            index = center + lag
            if index < 0:
                continue
            probes += 1
            q = primes[index]
            low, high = sorted((index, center))
            interval = sum(primes[low + 1: high + 1])
            # No crossing-prefix anchor enters this calculation. Every tested
            # residue is taken from the direct prime sum through its own q.
            value = direct_sum(options.primesum, DR, q, options.dr_threads)
            calls += 1
            for side, factor in enumerate(factors):
                common = gcd(factor, value)
                for modulus, prime in prime_powers_that_fail(common, interval, base):
                    require(target % modulus == value % modulus == 0 and interval % modulus > 0,
                            f"Invalid computed witness at lower cutoff {b}, lag {lag}")
                    candidates.append({
                        "lag": lag, "q": q, "factor_side": side, "modulus": modulus,
                        "base_prime": prime, "interval_modulus": interval % modulus,
                        "interval_sum": str(interval), "P_q_DR": str(value),
                    })
        if candidates:
            winner = min(candidates, key=candidate_key)
            return {"B": b, "t": t, "p": p, "tested_neighbors": probes, **winner}, calls
    raise ArithmeticError(f"No witness through lag {options.search_limit} for lower cutoff {b}")


def build(options):
    catalog = read(options.catalog)["all_triangular_nonprime_pairs"]
    base = sieve_primes(isqrt(max(row["UpperPrime"] for row in catalog) + options.max_width))
    witnesses = []
    controls = []
    dr_probes = 0
    for row in catalog:
        target = int(row["Sum"])
        if target == 1:
            require(row["Index"] == 1, "Unexpected unit target")
            controls.append({"target": 1, "reason": "no divisor greater than one"})
        elif target == 28:
            require((row["Endpoint"], row["Index"], row["UpperPrime"]) == (9, 7, 11),
                    "Unexpected cutoff for 28")
            primes, center = prime_window(11, base, options.search_limit, options.max_width)
            predecessor = primes[center - 1]
            preceding = direct_sum(options.primesum, DR, predecessor, options.dr_threads)
            require(predecessor == 7 and preceding + 11 == 28, "Failed control at 28")
            controls.append({"target": 28, "reason": "genuine hit", "previous_prime": predecessor,
                             "P_previous_DR": str(preceding)})
        else:
            witness, calls = certify_row(row, base, options)
            witnesses.append(witness)
            dr_probes += calls

    for row in sorted(witnesses, key=lambda item: item["p"], reverse=True)[:3]:
        value = direct_sum(options.primesum, LMO, row["q"], options.lmo_threads)
        require(value == int(row["P_q_DR"]), f"DR and LMO disagree at q={row['q']}")
        row["P_q_LMO"] = str(value)

    return {
        "catalog_rows": len(catalog),
        "witness_count": len(witnesses),
        "minimum_fixed_radius": max(abs(row["lag"]) for row in witnesses),
        "immediate_witness_count": sum(abs(row["lag"]) == 1 for row in witnesses),
        "prime_modulus_count": sum(row["modulus"] == row["base_prime"] for row in witnesses),
        "DR_neighbor_calls": dr_probes,
        "LMO_neighbor_calls": sum("P_q_LMO" in row for row in witnesses),
        "controls": controls,
        "witnesses": witnesses,
    }


def compact_json(report):
    rows = report.pop("witnesses")
    header = json.dumps(report, indent=2).removesuffix("\n}")
    witnesses = ",\n".join("    " + json.dumps(row, separators=(",", ":")) for row in rows)
    return f'{header},\n  "witnesses": [\n{witnesses}\n  ]\n}}\n'


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    bundled_primesum = TREE / "primesum-1.8" / "primesum.exe"
    parser.add_argument("--primesum", default=str(bundled_primesum) if bundled_primesum.is_file() else "primesum")
    parser.add_argument("--catalog", type=Path, default=TREE / "cobertura_36t.json")
    parser.add_argument("--certificate", type=Path, default=HERE / "certificate.json")
    parser.add_argument("--search-limit", type=int, default=96)
    parser.add_argument("--max-width", type=int, default=131072)
    parser.add_argument("--dr-threads", type=int, default=2)
    parser.add_argument("--lmo-threads", type=int, default=4)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    report = build(args)
    if args.write:
        args.certificate.write_text(compact_json(report.copy()), encoding="utf-8", newline="\n")
    else:
        require(report == read(args.certificate), "The independently rebuilt certificate differs")
    print(json.dumps({key: value for key, value in report.items() if key not in ("controls", "witnesses")}, indent=2))
