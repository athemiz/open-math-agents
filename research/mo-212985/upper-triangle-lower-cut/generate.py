"""Certify the lower jump at the triangular value T(1095997277)."""

from argparse import ArgumentParser
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from itertools import accumulate
from math import isqrt
from pathlib import Path
import json
import sys


HERE = Path(__file__).resolve().parent
WORK = HERE.parent
BASE = WORK / "lower-sixth-endpoint" / "generate.py"
MODULE = "UpperTriangleLowerCut"
B = 1_123_993_716
T = 1_095_997_277


def load_recipe():
    """Specialize the existing two numerical proof generators to this cutoff."""
    spec = spec_from_file_location("lower_cut_meissel_recipe", BASE)
    recipe = module_from_spec(spec)
    spec.loader.exec_module(recipe)
    recipe.CUTOFF = B
    recipe.ROOT = isqrt(B)
    recipe.STOP = recipe.ROOT + 1
    return recipe


def proof_source(recipe, rough, pairs, result, below, target, above):
    return f"""import FifthRoughCorrect
import FourthSemiprimeEval

namespace OMA.S_mo_212985.{MODULE}

open Progress FifthRough FourthMeissel BitSieve BitSieve.Certified.FourthCubeRows

set_option maxRecDepth 160000
set_option maxHeartbeats 0

{rough}
{pairs}
theorem prime_sum : primes ({B} : ℤ) = {result} := by
  have partition := FourthMeissel.meissel (v := {B}) (r := {recipe.RADIUS}) (by decide)
  rw [sifted, semiprimes] at partition
  have exactSum : primePrefix {B} = {result} := by omega
  exact (cast_primePrefix {B}).symm.trans (by exact_mod_cast exactSum)

theorem cutoff_not_prime : ¬ ({B} : ℕ).Prime := by
  intro prime
  have even : 2 ∣ ({B} : ℕ) := ⟨{B//2}, rfl⟩
  rcases (Nat.dvd_prime prime).mp even with impossible | impossible <;> omega

theorem prime_sum_before : primes ({B-1} : ℤ) = {result} := by
  have step : primePrefix {B} = primePrefix {B-1} := by
    change primePrefix ({B-1}+1) = primePrefix {B-1}
    unfold primePrefix
    rw [Nat.primesLE_succ, if_neg (show ¬ ({B-1}+1 : ℕ).Prime from cutoff_not_prime)]
  calc
    primes ({B-1} : ℤ) = (primePrefix {B-1} : ℤ) := (cast_primePrefix {B-1}).symm
    _ = (primePrefix {B} : ℤ) := congrArg (fun n : ℕ => (n : ℤ)) step.symm
    _ = primes ({B} : ℤ) := cast_primePrefix {B}
    _ = {result} := prime_sum

theorem lower_bracket : others ({B-1} : ℤ) = {below} ∧ others ({B} : ℤ) = {above} := by
  have left := Progress.partition ({B-1} : ℤ)
  have right := Progress.partition ({B} : ℤ)
  rw [prime_sum_before] at left
  rw [prime_sum] at right
  have totalLeft := twice_total {B-1}
  have totalRight := twice_total {B}
  norm_num at totalLeft totalRight
  exact ⟨by omega, by omega⟩

theorem triangular_value : total ({T} : ℤ) = {target} := by
  have twice := twice_total {T}
  norm_num at twice
  omega

theorem strict_bracket :
    others ({B-1} : ℤ) < total ({T} : ℤ) ∧ total ({T} : ℤ) < others ({B} : ℤ) := by
  rw [lower_bracket.1, lower_bracket.2, triangular_value]
  decide

private theorem others_monotone : Monotone others := by
  intro a b order
  unfold others
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro z member
    obtain ⟨inInterval, keep⟩ := Finset.mem_filter.mp member
    obtain ⟨left, right⟩ := Finset.mem_Icc.mp inInterval
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨left, right.trans order⟩, keep⟩
  · intro z member _
    have positive := (Finset.mem_Icc.mp (Finset.mem_filter.mp member).1).1
    omega

/-- An open gap between adjacent lower cuts contains no nonprime prefix. -/
theorem strict_nonprime_gap {{n x : ℤ}} (lower : others n < x) (upper : x < others (n + 1)) :
    x ∉ nonprimeSums := by
  rintro ⟨b, _, eq⟩
  change x = others b at eq
  rcases le_or_gt b n with le | gt
  · have bound := others_monotone le
    omega
  · have bound := others_monotone (show n + 1 ≤ b by omega)
    omega

theorem no_nonprime_sum_in_interval {{x : ℤ}} (lower : {below} < x) (upper : x < {above}) :
    x ∉ nonprimeSums := by
  apply strict_nonprime_gap (n := {B-1})
  · rwa [lower_bracket.1]
  · change x < others ({B} : ℤ)
    rwa [lower_bracket.2]

theorem interval_disjoint : Disjoint (Set.Ioo ({below} : ℤ) {above}) nonprimeSums := by
  apply Set.disjoint_left.mpr
  intro x height
  exact no_nonprime_sum_in_interval height.1 height.2

theorem triangular_value_skipped : ({target} : ℤ) ∉ nonprimeSums :=
  no_nonprime_sum_in_interval (by decide) (by decide)

#print axioms prime_sum
#print axioms cutoff_not_prime
#print axioms prime_sum_before
#print axioms lower_bracket
#print axioms triangular_value
#print axioms strict_bracket
#print axioms interval_disjoint
#print axioms triangular_value_skipped

end OMA.S_mo_212985.{MODULE}
"""


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--primesum", type=Path)
    opts = cli.parse_args()
    recipe = load_recipe()
    primes = recipe.sieve_primes(recipe.ORACLE_CAP)
    bits = bytearray(recipe.ORACLE_CAP + 1)
    for p in primes:
        bits[p] = 1
    prefix = list(accumulate(n if marked else 0 for n, marked in enumerate(bits)))
    assert B % 2 == 0 and B > 2 and B < recipe.RADIUS**3
    assert B // recipe.FIRST <= recipe.ORACLE_CAP
    rough, sifted, levels, max_leaf, states = recipe.numerical_proof(primes, prefix)
    pairs, correction = recipe.semiprime_proof(bits, prefix)
    result = sifted - correction
    below = recipe.triangular(B - 1) - result
    above = recipe.triangular(B) - result
    target = recipe.triangular(T)
    assert below < target < above and above - below == B
    checks = {}
    if opts.primesum:
        binary = opts.primesum.resolve(strict=True)
        for endpoint in (B - 1, B):
            checks[endpoint] = {method: recipe.prime_sum(binary, endpoint, method)
                                for method in ("--deleglise_rivat", "--lmo")}
            assert all(n == result for n in checks[endpoint].values())
    record = dict(cutoff=B, triangular_index=T, triangular_value=target,
                  prime_sum=result, nonprime_sum_before=below, nonprime_sum_at_cutoff=above,
                  distance_from_left=target-below, excess=above-target, radius=recipe.RADIUS,
                  sqrt=recipe.ROOT, sifted=sifted, semiprime_correction=correction,
                  rough_levels=levels, rough_states=states, rough_leaf_max=max_leaf,
                  semiprime_quotient_max=B//recipe.FIRST, oracle_cap=recipe.ORACLE_CAP,
                  numerical_recipe=str(BASE.relative_to(WORK)).replace("\\", "/"),
                  numerical_recipe_sha256=sha256(BASE.read_bytes()).hexdigest(), independent_checks=checks)
    source = proof_source(recipe, rough, pairs, result, below, target, above)
    record.update(recipe.write_source(HERE, MODULE, source))
    (HERE / "manifest.json").write_text(json.dumps(record, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(record, indent=2))


if __name__ == "__main__":
    sys.dont_write_bytecode = True
    main()
