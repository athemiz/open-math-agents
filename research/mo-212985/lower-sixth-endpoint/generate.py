"""Generate one kernel-checked weighted prime sum for the sixth lower cut."""

from argparse import ArgumentParser
from functools import cache
from itertools import accumulate
from math import gcd, isqrt
from pathlib import Path
import json
import sys


HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from aggregate234_generate import mask_literal, sieve_primes
from aggregate234_manifest import prime_sum, write_source


CUTOFF = 663_430_730
TRIANGULAR_INDEX = 646_460_121
RADIUS = 1103
ROOT = isqrt(CUTOFF)
FIRST = RADIUS + 1
STOP = ROOT + 1
ORACLE_CAP = 1_216_847
MODULE = "LowerSixthEndpoint"


def triangular(n):
    return n * (n + 1) // 2


def numerical_proof(primes, prefix):
    wheel_terms = [
        n if gcd(n, 210) == 1 else 0 for n in range(210)
    ]
    wheel_weights = list(accumulate(wheel_terms))
    wheel_counts = list(accumulate(bool(n) for n in wheel_terms))
    levels = [p for p in primes if 7 < p <= RADIUS]
    leaf_inputs = set()

    def wheel(n):
        cycles, tail = divmod(n, 210)
        return (5040 * cycles**2 + 210 * cycles * wheel_counts[tail]
                + wheel_weights[tail] + sum(p for p in (2, 3, 5, 7) if p <= n) - (n > 0))

    @cache
    def rough(j, n):
        if j == 0:
            return wheel(n)
        p = levels[j - 1]
        if n < p * p:
            leaf_inputs.add(n)
            return prefix[n]
        return rough(j - 1, n) - p * (rough(j - 1, n // p) - prefix[p - 1])

    assert len(levels) == 181 and levels[-1] == RADIUS and CUTOFF < FIRST**3
    lines = []
    shifted = wheel(CUTOFF)
    for j, p in enumerate(levels):
        branch = rough(j, CUTOFF // p)
        lines.append(f"private theorem branch{j} : q{j} ({CUTOFF} / {p}) = {branch} := by fourth_kernel_rfl\n")
    lines += [f"\nprivate theorem sifted : LegendreSieve.S {CUTOFF} {FIRST} = {rough(len(levels), CUTOFF)} := by\n",
              f"  have state0 : q0 {CUTOFF} = {shifted} := by fourth_kernel_rfl\n"]
    for j, p in enumerate(levels):
        shifted -= p * (rough(j, CUTOFF // p) - prefix[p - 1])
        lines += [f"  have state{j + 1} : q{j + 1} {CUTOFF} = {shifted} := by\n",
                  f"    simp only [q{j + 1}, if_neg (by decide : ¬ {CUTOFF} < {p*p}), state{j}, branch{j}]\n"]
    lines += [f"  have partition := sifted_eq {CUTOFF} {RADIUS - 7}\n",
              f"  have levels : RoughRecursion.descending {RADIUS - 7} = l{len(levels)} :=\n",
              "    FourthRough.levels_eq.symm\n",
              "  rw [levels] at partition\n",
              f"  exact partition.symm.trans ((sound{len(levels)} {CUTOFF}).symm.trans state{len(levels)})\n"]
    assert shifted == rough(len(levels), CUTOFF) and max(leaf_inputs) <= ORACLE_CAP
    return "".join(lines), shifted, len(levels), max(leaf_inputs), rough.cache_info().currsize


def semiprime_proof(bits, prefix):
    mask = mask_literal(bits[FIRST:STOP])
    semiprime_values = {
        p: p * (prefix[CUTOFF // p] - prefix[p - 1])
        for p in range(FIRST, STOP) if bits[p]
    }
    lines = [f"""private def mask : ℕ := {mask}

private theorem mask_ok :
    mask = lowBits (FourthSmallBand001.mask >>> 0) {STOP - FIRST} := by fourth_kernel_rfl

private theorem bit_ok {{p : ℕ}} (lower : {RADIUS} < p) (upper : p ≤ {ROOT}) :
    mask.testBit (p - {FIRST}) = false ↔ p.Prime := by
  rw [mask_ok]
  have checked := mask_segment_prime_iff (a := {RADIUS}) (offset := 0) (k := {STOP - FIRST})
    (rows_ok 262144) (by decide) (by decide) (by decide) FourthSmallBand001.mask_ok (by decide)
    (show p - {FIRST} < {STOP - FIRST} by omega)
  simpa only [show {RADIUS} + 0 + 1 + (p - {FIRST}) = p by omega] using checked

private def computed (left right : ℕ) :=
  evalSlice {CUTOFF} {RADIUS} mask FifthRough.read left right

private theorem add_slices {{a b c l r total : ℕ}} (ab : a ≤ b) (bc : b ≤ c)
    (left : computed a b = l) (right : computed b c = r) (sum : l + r = total) :
    computed a c = total :=
  (slice_join ab bc).trans ((congrArg₂ (· + ·) left right).trans sum)

private theorem computed_sound : computed {FIRST} {STOP} = semiprimeSum {CUTOFF} {RADIUS} := by
  have root : ({CUTOFF} : ℕ).sqrt = {ROOT} := (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  apply evalSemiprimes_sound (show {STOP} = ({CUTOFF} : ℕ).sqrt + 1 by rw [root])
  · intro p hp hs
    exact bit_ok hp (by omega)
  · intro p _ _
    exact FifthRough.read_correct (p - 1)
  · intro p _ _
    exact FifthRough.read_correct ({CUTOFF} / p)

"""]
    slices = []
    for a in range(FIRST, STOP, 256):
        b = min(STOP, a + 256)
        weight = sum(semiprime_values.get(p, 0) for p in range(a, b))
        slices.append((a, b, weight))
        lines.append(f"private theorem slice{a} : computed {a} {b} = {weight} := by fourth_kernel_rfl\n")
    correction = sum(weight for _, _, weight in slices)
    lines += [f"\nprivate theorem semiprimes : semiprimeSum {CUTOFF} {RADIUS} = {correction} := by\n",
              "  apply computed_sound.symm.trans\n",
              f"  have sum0 := slice{FIRST}\n"]
    running = slices[0][2]
    for i, (a, b, weight) in enumerate(slices[1:], 1):
        running += weight
        lines += [f"  have sum{i} : computed {FIRST} {b} = {running} :=\n",
                  f"    add_slices (b := {a}) (by decide) (by decide) sum{i-1} slice{a} (by decide)\n"]
    lines.append(f"  exact sum{len(slices)-1}\n")
    return "".join(lines), correction


def generate(primesum):
    primes = sieve_primes(ORACLE_CAP)
    bits = bytearray(ORACLE_CAP + 1)
    for p in primes:
        bits[p] = 1
    prefix = list(accumulate(n if prime else 0 for n, prime in enumerate(bits)))
    assert CUTOFF // FIRST <= ORACLE_CAP and ROOT <= ORACLE_CAP
    rough, sifted, levels, max_leaf, states = numerical_proof(primes, prefix)
    pairs, correction = semiprime_proof(bits, prefix)
    result = sifted - correction
    value = triangular(CUTOFF) - result
    assert value == triangular(TRIANGULAR_INDEX)
    external = {}
    if primesum is not None:
        external = {algorithm: prime_sum(primesum, CUTOFF, algorithm)
                    for algorithm in ("--deleglise_rivat", "--lmo")}
        assert all(check == result for check in external.values())

    source = f"""import FifthRoughCorrect
import FourthSemiprimeEval

namespace OMA.S_mo_212985.LowerSixthEndpoint

open Progress FifthRough FourthMeissel BitSieve BitSieve.Certified.FourthCubeRows

set_option maxRecDepth 160000
set_option maxHeartbeats 0

{rough}
{pairs}
theorem prime_sum : primes ({CUTOFF} : ℤ) = {result} := by
  have partition := FourthMeissel.meissel (v := {CUTOFF}) (r := {RADIUS}) (by decide)
  rw [sifted, semiprimes] at partition
  have exactSum : primePrefix {CUTOFF} = {result} := by omega
  exact (cast_primePrefix {CUTOFF}).symm.trans (by exact_mod_cast exactSum)

theorem not_prime : ¬ ({CUTOFF} : ℕ).Prime := by
  intro prime
  have even : 2 ∣ ({CUTOFF} : ℕ) := ⟨{CUTOFF // 2}, rfl⟩
  rcases (Nat.dvd_prime prime).mp even with impossible | impossible <;> omega

theorem lower_value : others ({CUTOFF} : ℤ) = {value} := by
  have big := twice_total {CUTOFF}
  have part := Progress.partition ({CUTOFF} : ℤ)
  rw [prime_sum] at part
  norm_num at big
  omega

theorem lower_eq : others ({CUTOFF} : ℤ) = total ({TRIANGULAR_INDEX} : ℤ) := by
  rw [lower_value]
  have small := twice_total {TRIANGULAR_INDEX}
  norm_num at small
  omega

#print axioms prime_sum
#print axioms not_prime
#print axioms lower_value
#print axioms lower_eq

end OMA.S_mo_212985.LowerSixthEndpoint
"""
    record = dict(cutoff=CUTOFF, triangular_index=TRIANGULAR_INDEX, triangular_value=value,
                  radius=RADIUS, sqrt=ROOT, rough_levels=levels, rough_states=states,
                  rough_leaf_max=max_leaf, semiprime_quotient_max=CUTOFF // FIRST,
                  sifted=sifted, semiprime_correction=correction, prime_sum=result,
                  independent_checks=external, **write_source(HERE, MODULE, source))
    (HERE / "manifest.json").write_text(json.dumps(record, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(record, indent=2))


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--primesum", type=Path)
    args = cli.parse_args()
    generate(args.primesum.resolve(strict=True) if args.primesum else None)
