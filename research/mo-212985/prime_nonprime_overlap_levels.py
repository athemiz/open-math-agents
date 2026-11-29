"""Audit prime/nonprime prefix overlap levels and collinear count triples."""

import argparse
import hashlib
import json
import subprocess
from collections import defaultdict
from itertools import combinations
from math import gcd, isqrt
from pathlib import Path


HERE = Path(__file__).resolve().parent
ALGORITHMS = ("--deleglise-rivat", "--gourdon")


def prime_count(executable, n):
    counts = [
        int(subprocess.check_output([str(executable), str(n), algorithm, "--threads=1"], text=True))
        for algorithm in ALGORITHMS
    ]
    if counts[0] != counts[1]:
        raise ArithmeticError(f"primecount disagreement at {n}: {counts}")
    return counts[0]


def overlap(B, p, Y, q, k):
    return {"B": B, "p": p, "Y": Y, "pi_B": q, "pi_p": k, "m": k - q}


def count_geometry(points):
    levels = defaultdict(list)
    for point in points:
        levels[point["m"]].append(point["B"])
    triples = []
    for u, v, w in combinations(points, 3):
        x1, y1 = v["pi_B"] - u["pi_B"], v["pi_p"] - u["pi_p"]
        x2, y2 = w["pi_B"] - u["pi_B"], w["pi_p"] - u["pi_p"]
        if x1 * y2 != x2 * y1:
            continue
        triple = {"B": [point["B"] for point in (u, v, w)]}
        if x1:
            common = gcd(x1, y1)
            numerator, denominator = y1 // common, x1 // common
            triple["slope"] = [numerator, denominator]
            triple["level"] = denominator * u["pi_p"] - numerator * u["pi_B"]
        else:
            triple["vertical_pi_B"] = u["pi_B"]
        triples.append(triple)
    return {
        "collinear_triples": triples,
        "repeated_levels": {m: bounds for m, bounds in sorted(levels.items()) if len(bounds) > 1},
        "first_two_levels": [
            {"m": m, "B": levels[m]} for m in sorted(levels)[:2]
        ],
    }


def sieve(n):
    flags = bytearray(b"\x01") * (n + 1)
    flags[0:2] = b"\x00\x00"
    for p in range(2, isqrt(n) + 1):
        if flags[p]:
            flags[p*p::p] = bytes(1 + (n - p*p) // p)
    return flags


def direct_scan(B_limit):
    cap = 4 * B_limit
    while True:
        flags = sieve(cap)
        primes = [p for p, is_prime in enumerate(flags) if is_prime]
        end_C = B_limit * (B_limit + 1) // 2 - sum(p for p in primes if p <= B_limit)
        if sum(primes) >= end_C:
            break
        cap *= 2

    points = []
    q = k = C = P = 0
    for B in range(1, B_limit + 1):
        if flags[B]:
            q += 1
            continue
        C += B
        while P < C:
            P += primes[k]
            k += 1
        if P == C:
            points.append(overlap(B, primes[k - 1], C, q, k))
    if C != end_C:
        raise ArithmeticError("lower endpoint audit failed")
    return {
        "B_limit": B_limit,
        "sieve_limit": cap,
        "C_at_B_limit": end_C,
        "first_upper_prime_reaching_C_at_B_limit": primes[k - 1],
        "P_at_that_prime": P,
        "points": points,
        **count_geometry(points),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path,
                        default=HERE.parent / "outputs" / "auditoria_normas_a154587.json")
    parser.add_argument("--output", type=Path, default=HERE / "prime_nonprime_overlap_levels.json")
    parser.add_argument("--primecount", type=Path, required=True)
    args = parser.parse_args()

    raw = args.source.read_bytes()
    source = json.loads(raw)
    exe = args.primecount.resolve()
    points = [
        overlap(r["B"], r["p"], r["Y"], prime_count(exe, r["B"]), prime_count(exe, r["p"]))
        for r in source["rows"]
    ]
    if len(points) != 13 or any(u["B"] >= v["B"] or u["p"] >= v["p"] for u, v in zip(points, points[1:])):
        raise ValueError("expected the 13 known overlaps in increasing order")

    result = {
        "source": args.source.name,
        "source_sha256": hashlib.sha256(raw).hexdigest(),
        "primecount_version": subprocess.check_output([str(exe), "--version"], text=True).splitlines()[0],
        "primecount_algorithms": ALGORITHMS,
        "known": {"points": points, **count_geometry(points)},
        "independent_scan": direct_scan(300_000),
    }
    scanned = {r["B"]: r for r in result["independent_scan"]["points"]}
    for row in points:
        if row["B"] <= 300_000 and row != scanned.get(row["B"]):
            raise ArithmeticError(f"the direct scan disagrees on {row}")
    result["independent_scan"]["additional_points"] = sorted(scanned.keys() - {r["B"] for r in points})
    args.output.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    for name in ("known", "independent_scan"):
        section = result[name]
        print(name, len(section["points"]), "points", len(section["collinear_triples"]), "triples",
              "repeated levels:", section["repeated_levels"])


if __name__ == "__main__":
    main()
