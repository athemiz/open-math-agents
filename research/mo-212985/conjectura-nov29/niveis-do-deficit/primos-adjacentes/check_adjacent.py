#!/usr/bin/env python3
"""Replay the consecutive-prime and anisotropic tests at integer deficit levels."""

import argparse
from bisect import bisect_left
from itertools import accumulate
import json
from math import isqrt
from pathlib import Path
import sys


HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from check_levels import sieve


def triangle(t):
    return t * (t + 1) // 2


def nonresidue(prime):
    for a in range(2, prime):
        if pow(a, (prime - 1) // 2, prime) == prime - 1:
            return a
    raise ValueError(f"no nonresidue for {prime}")


def replay(stop):
    flags = sieve(6 * stop)
    primes = [p for p in range(2, len(flags)) if flags[p]]
    masses = list(accumulate(primes))
    lower = rank = last_level = 0
    anisotropic_losses = 0
    first_residue_survivors = []
    floor_residue_survivors = []
    old_norm_survivors = []
    triples = []
    for b in range(1, stop + 1):
        if flags[b]:
            continue
        lower += b
        rank += 1
        final_level = (isqrt(8 * lower + 1) - 1) // 2 - rank
        assert final_level >= last_level
        for k in range(last_level + 1, final_level + 1):
            w = k + rank

            def reaches_level(mass):
                if mass <= lower - b:
                    return False
                if mass >= lower:
                    return True
                m = b * w + mass - lower
                return m * (m + b) <= 2 * b * b * mass

            i = bisect_left(masses, True, key=reaches_level)
            if not 0 < i < len(primes) - 1:
                raise ValueError("prime sieve does not cover the crossing and its successor")
            p, q = primes[i:i + 2]
            y, next_mass = masses[i:i + 2]
            t = triangle(w)
            a, e = y - t, lower - t
            assert -p < a < p and 0 <= e < b - w < p
            twin = a % p == 0 and (next_mass - lower) % q == 0
            n = nonresidue(p)
            form = (a * a - n * e * e) % p == 0
            if a % p == 0:
                first_residue_survivors.append([k, b, w, p, q, e])
            if a % p == 0 and not form:
                anisotropic_losses += 1
            exact = a == e == 0
            assert twin == form == exact
            if exact:
                triples.append([k, b, w, p, q, y])

            u = w if e == 0 else w - 1
            distance = y - triangle(u)
            assert 0 <= distance < 2 * p
            if distance % p == 0:
                alias = distance == p
                assert alias or exact
                assert ((next_mass - triangle(u)) % q == 0) == exact
                assert ((i - triangle(u)) % 2 == 0) == exact
                floor_residue_survivors.append([k, b, u, p, q, distance, alias])

            m = b * w + y - lower
            old_norm = m * (m + b) - 2 * b * b * y
            if old_norm % p == 0:
                old_norm_survivors.append([k, b, p, old_norm, a, e, n, (a * a - n * e * e) % p])
        last_level = final_level
    return {
        "lower_cutoff": stop,
        "levels": last_level,
        "upper_ceiling_residue_survivors": first_residue_survivors,
        "excluded_by_second_residue": anisotropic_losses,
        "upper_floor_residue_survivors": floor_residue_survivors,
        "old_norm_survivors": old_norm_survivors,
        "triples": triples,
    }


def catalog(path):
    data = json.loads(path.read_text(encoding="utf-8"))["known_anchors"]
    records = []
    for item in data:
        t, b, p, excess = (
            item[k] for k in ("triangular_index", "lower_anchor", "terminal_prime", "excess")
        )
        assert 0 <= excess < b
        delta = b - excess
        alias = excess > t + 1
        assert alias == (1 <= delta <= b - t - 2)
        records.append({
            "p": p, "t": t, "lower_cutoff": b, "lower_excess": excess,
            "lower_h": b - t, "next_triangle_distance": t + 1,
            "ceiling_residue_passes": excess < b - t, "lower_cell_alias": alias,
        })
    return records


def main():
    if not __debug__:
        raise RuntimeError("run the verifier with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stop", type=int, default=1_000_000)
    parser.add_argument("--catalog", type=Path, default=HERE.parents[2] / "two_index_windows.json")
    parser.add_argument("--check", type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    record = {"replay": replay(args.stop), "known_upper_triangles": catalog(args.catalog)}
    if args.check:
        assert record == json.loads(args.check.read_text(encoding="utf-8"))
    encoded = json.dumps(record, indent=2) + "\n"
    if args.output:
        args.output.write_text(encoded, encoding="utf-8")
    print(encoded)


if __name__ == "__main__":
    main()
