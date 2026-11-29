"""Emit Lean statements with published prime-sum anchors as explicit hypotheses."""

import argparse
import json
from math import prod
from pathlib import Path


def render(data):
    lines = ["import upper248_RankWindow", "", "namespace OMA.S_mo_212985.UpperRankWindow", "",
             "open Progress", "",
             "private theorem wheel_2 : (2 : ℕ).totient = 1 := Nat.totient_two", ""]
    factors = data["wheel_factors"]
    for i, prime in enumerate(factors[1:], 1):
        prev = prod(factors[:i])
        mod = prev * prime
        count = prod(p - 1 for p in factors[:i+1])
        lines += [f"private theorem wheel_{mod} : ({mod} : ℕ).totient = {count} := by",
                  f"  change ({prev} * {prime} : ℕ).totient = {count}",
                  f"  rw [Nat.totient_mul (by decide : Nat.Coprime {prev} {prime}), wheel_{prev},",
                  f"    Nat.totient_prime (by decide : Nat.Prime {prime})]", ""]
    for case in data["cases"]:
        n = case["decimal_exponent"]
        row = case["wheel"]
        A, Y, M, cycles = (row[k] for k in ("A", "Y", "modulus", "cycles"))
        K, totient, t0, delta = (row[k] for k in ("rank_limit", "totient", "t0", "delta"))
        lines += [f"private def cert_{n} :",
                  f"    RankCertificate {A} {K} ({cycles} * {M} : ℕ)",
                  f"      (2 * ({t0} : ℤ) + 1) {delta} where",
                  f"  num := {row['num']}", f"  den := {row['den']}", f"  height := {row['height']}",
                  f"  bin := {row['bin']}", "  den_nonneg := by decide", "  height_bound := by decide",
                  "  lower := by decide", "  upper := by decide", "",
                  f"/-- The supplied value of `P(10^{n})` is the sole prime-sum anchor. -/",
                  f"theorem decimal_{n} {{x : ℕ}}",
                  f"    (anchor : primes ({A} : ℤ) = {Y})",
                  f"    (lo : {A} ≤ x) (hi : x ≤ {row['inclusive_last_cut']}) :",
                  "    primes (x : ℤ) ∉ integerSums :=",
                  f"  no_triangle_in_window (A := {A}) (M := {M}) (cycles := {cycles})",
                  f"    (K := {K}) (t0 := {t0}) (delta := {delta})",
                  "    (by decide) (by decide)",
                  f"    (by simpa only [wheel_{M}] using (show {cycles} * {totient} ≤ {K} by decide))",
                  f"    (by decide) anchor (by decide) (by decide) cert_{n} lo (by omega)", "",
                  f"#print axioms decimal_{n}", ""]
    lines += ["end OMA.S_mo_212985.UpperRankWindow", ""]
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("record", type=Path)
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    args.destination.write_bytes(render(json.loads(args.record.read_bytes())).encode("utf-8"))


if __name__ == "__main__":
    main()
