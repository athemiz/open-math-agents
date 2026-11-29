"""Replay paired prime and nonprime residues around the genuine lower catalog."""

import argparse
import json
from math import gcd, isqrt
from pathlib import Path
import runpy


HERE = Path(__file__).resolve().parent
RADIUS = 16
WIDTH = 4096
HELPERS = runpy.run_path(str(HERE.parent / "testemunhas-de-um-prefixo" / "verify.py"))
sieve_primes = HELPERS["sieve_primes"]
prime_window = HELPERS["prime_window"]


def lower_terms(center, base):
    def is_nonprime(n):
        if n == 1:
            return True
        for q in base:
            if q*q > n:
                return False
            if n % q == 0:
                return True
        raise ArithmeticError("Missing trial divisors")

    assert is_nonprime(center)
    terms = {0: center}
    for step in (-1, 1):
        current = center
        for r in range(1, RADIUS + 1):
            current += step
            while current > 0 and not is_nonprime(current):
                current += step
            if current < 4:
                break
            terms[step*r] = current
    return terms


def replay():
    source = HERE.parent / "niveis-do-deficit" / "catalogo" / "catalog.json"
    rows = json.loads(source.read_text(encoding="utf-8"))["rows"]
    base = sieve_primes(isqrt(max(row["p"] for row in rows) + WIDTH))
    records = []
    for row in rows:
        b, t, p, excess = (row[key] for key in ("B", "t", "p", "E"))
        target = int(row["target"])
        assert t*(t+1)//2 == target == b*(b+1)//2 - int(row["P_B"])
        assert int(row["P_p"]) == target + excess and 0 <= excess < p
        primes, center = prime_window(p, base, RADIUS, WIDTH)
        nonprimes = lower_terms(b, base)
        lower_gcds = gcd(t, b), gcd(t+1, nonprimes[1])
        lower_span = nonprimes[1]-b
        assert (b-lower_span*t) % (lower_gcds[0]*lower_gcds[1]) == 0
        crt_checks = 0
        for sign0 in (-1, 1):
            for sign1 in (-1, 1):
                d0 = gcd(t, p-sign0)
                d1 = gcd(t+1, p-sign1)
                representative = (sign0-sign1)*t + sign0
                assert (p-representative) % (d0*d1) == 0
                if p > 2*t+1:
                    assert d0*d1 <= p+2*t+1
                    crt_checks += 1
        jumps = {
            r: primes[center+r] - lower
            for r, lower in nonprimes.items()
            if center+r >= 0 and primes[center+r] > 2
        }
        later = {r: sum(jumps[j] for j in range(1, r+1)) for r in jumps if r > 0}
        earlier = {r: sum(jumps[j] for j in range(1-r, 1))
                   for r in range(1, RADIUS + 1)
                   if all(j in jumps for j in range(1-r, 1))}
        assert all(jumps[j] >= jumps[j-1] for j in jumps if j-1 in jumps)

        tested, labeled, strict = 0, 0, 0
        witnesses = []
        for r, before in earlier.items():
            for s, after in later.items():
                tested += 1
                d0 = gcd(t, excess+after)
                d1 = gcd(t+1, excess-before)
                modulus = d0*d1
                determinant = (t+1)*r*after - t*s*before
                coefficient = (t+1)*r + t*s
                assert determinant > 0
                assert (coefficient*excess + determinant) % modulus == 0
                if min(d0, d1) == 1:
                    continue
                labeled += 1
                if 0 < determinant < modulus:
                    strict += 1
                if determinant % modulus and not witnesses:
                    witnesses.append([r, s, d0, d1, determinant % modulus])

        h_left, h_right = earlier[1], later[1]
        forward_d0 = gcd(t, excess-h_left)
        forward_d1 = gcd(t+1, excess+h_right)
        forward_det = t*h_right - (t+1)*h_left
        assert ((2*t+1)*excess + forward_det) % (forward_d0*forward_d1) == 0
        left_equalities = gcd(t, excess-h_left, excess-earlier[2])
        right_equalities = gcd(t+1, excess+h_right, excess+later[2])
        four_labels = (
            left_equalities > jumps[0]-jumps[-1]
            and right_equalities > jumps[2]-jumps[1]
        )
        assert (not four_labels and not witnesses and not strict) or excess > 0
        records.append({
            "B": b, "t": t, "p": p, "excess": excess,
            "pairs": tested, "both_labels": labeled, "strict_exclusions": strict,
            "first_nonzero_joint_residue": witnesses[0] if witnesses else None,
            "lower_level_gcds": list(lower_gcds), "lower_successor_span": lower_span,
            "crt_bounds": crt_checks,
            "forward_immediate": [forward_d0, forward_d1, forward_det],
            "four_neighbor_exclusion": four_labels,
        })
    return {
        "radius": RADIUS, "rows": records,
        "pairs": sum(row["pairs"] for row in records),
        "both_labels": sum(row["both_labels"] for row in records),
        "strict_exclusions": sum(row["strict_exclusions"] for row in records),
        "crt_bounds": sum(row["crt_bounds"] for row in records),
        "rejected_B": [row["B"] for row in records if row["first_nonzero_joint_residue"]],
        "four_neighbor_exclusions": [row["B"] for row in records if row["four_neighbor_exclusion"]],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    result = replay()
    record = HERE / "paired_controls.json"
    if args.write:
        record.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    else:
        assert result == json.loads(record.read_text(encoding="utf-8"))
    print({key: value for key, value in result.items() if key != "rows"})


if __name__ == "__main__":
    main()
