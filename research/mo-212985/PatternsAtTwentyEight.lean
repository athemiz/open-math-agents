import FourthSmallPrefix

namespace OMA.S_mo_212985.LocalPatterns

open Progress FourthMeissel

set_option maxRecDepth 160000
set_option maxHeartbeats 0

open Lean Elab Tactic in
local elab "lookup_rfl" : tactic => do
  let goal ← getMainGoal
  match ← goal.getType with
  | .app (.app (.app (.const ``Eq us) α) _) rhs =>
    goal.assign (mkApp2 (mkConst ``Eq.refl us) α rhs)
    replaceMainGoal []
  | _ => throwError "expected a table equality"

private theorem from_table (x v : ℕ) (lo : 1103 ≤ x) (hi : x ≤ 1216847)
    (entry : FourthSmallPrefix.read x = v) : primes (x : ℤ) = (v : ℤ) := by
  rw [← cast_primePrefix, ← FourthSmallPrefix.read_correct lo hi, entry]

theorem false_positive_sums :
    primes 1038251 = 40394296246 ∧
    others 296751 = 40394322343 ∧ total 284233 = 40394341261 ∧
    others 296750 < primes 1038251 ∧ total 284232 < primes 1038251 := by
  have upper := from_table 1038251 40394296246 (by decide) (by decide) (by lookup_rfl)
  have lower := from_table 296751 3636404033 (by decide) (by decide) (by lookup_rfl)
  have prev := from_table 296750 3636404033 (by decide) (by decide) (by lookup_rfl)
  have b := twice_total 296751
  have bprev := twice_total 296750
  have a := twice_total 284233
  have aprev := twice_total 284232
  have partitionB := partition 296751
  have partitionPrev := partition 296750
  norm_num1 at upper lower prev b bprev a aprev
  omega

/-- The seven positions start at center minus three. -/
theorem false_positive_patterns (j : ℕ) (hj : j ≤ 6) :
    ((1038248+j).Prime ↔ (8+j).Prime) ∧
    ((296748+j).Prime ↔ (6+j).Prime) ∧
    ((284230+j).Prime ↔ (4+j).Prime) := by
  interval_cases j <;> norm_num

theorem equality_of_excess_residues :
    (others 296751 - primes 1038251) % 3 = 0 ∧
    (total 284233 - primes 1038251) % 3 = 0 ∧
    primes 1038251 < others 296751 ∧ primes 1038251 < total 284233 := by
  obtain ⟨p,b,a,_⟩ := false_positive_sums
  rw [p,b,a]
  decide

/-- Three specified positions of the radius-four word already determine A. -/
theorem radius_four_recovers_index {a : ℕ}
    (h0 : a.Prime) (h2 : (a-2).Prime) (h4 : (a-4).Prime) : a = 7 := by
  have n4 := h4.two_le
  by_contra h
  have large : 7 < a := by
    by_contra! small
    have six : a = 6 := by omega
    subst a
    exact (by decide : ¬ Nat.Prime 6) h0
  have nonzero (p : ℕ) (hp : p.Prime) (gt : 3 < p) : p % 3 ≠ 0 := by
    intro divisible
    have dvd := Nat.dvd_of_mod_eq_zero divisible
    have equal := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp dvd
    omega
  have u := nonzero a h0 (by omega)
  have v := nonzero (a-2) h2 (by omega)
  have w := nonzero (a-4) h4 (by omega)
  omega

private theorem monotone_primes : Monotone primes := by
  intro x y hxy
  unfold primes
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n hn
    obtain ⟨hI,hP⟩ := Finset.mem_filter.mp hn
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hI
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlo, hhi.trans hxy⟩, hP⟩
  · intro n hn _
    have hlo := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    omega

theorem radius_four_recovers_prime_sum {a p : ℕ} (prime : p.Prime)
    (prev : total ((a : ℤ)-1) < primes (p : ℤ))
    (reached : primes (p : ℤ) ≤ total (a : ℤ))
    (h0 : a.Prime) (h2 : (a-2).Prime) (h4 : (a-4).Prime) :
    p = 11 ∧ primes (p : ℤ) = 28 := by
  have ha := radius_four_recovers_index h0 h2 h4
  subst a
  have h6 : total ((7 : ℕ) - (1 : ℤ)) = 21 := by decide
  have h7 : total ((7 : ℕ) : ℤ) = 28 := by decide
  have h10 : primes (10 : ℤ) = 17 := by decide
  have h13 : primes (13 : ℤ) = 41 := by decide
  rw [h6] at prev
  rw [h7] at reached
  have lower : 10 < p := by
    by_contra! no
    have bound := monotone_primes (show (p : ℤ) ≤ 10 by omega)
    omega
  have upper : p < 13 := by
    by_contra! no
    have bound := monotone_primes (show 13 ≤ (p : ℤ) by omega)
    omega
  have hp : p = 11 := by
    by_contra no
    have twelve : p = 12 := by omega
    subst p
    exact (by decide : ¬ Nat.Prime 12) prime
  subst p
  decide

#print axioms false_positive_sums
#print axioms false_positive_patterns
#print axioms equality_of_excess_residues
#print axioms radius_four_recovers_index
#print axioms radius_four_recovers_prime_sum

end OMA.S_mo_212985.LocalPatterns
