import PrimeHistoryData
import LocalPrimeMasses
import SixthUpper
import FastFourthKernel

namespace OMA.S_mo_212985.PrimeHistory

open FourthMeissel BitSieve LocalPrimeMasses
open BitSieve.Certified.LocalPrimeMassRows

local notation "p₆" => (2983842709 : ℕ)
local notation "r₆" => (2983842671 : ℕ)
local notation "y₆" => (208955344344897381 : ℕ)

/-- Bit zero marks the predecessor, bit 38 marks the terminal prime. -/
private theorem sixth_gap_slice :
    lowBits (sixth_left_mask >>> 131033) 39 = 274877906942 := by
  fourth_kernel_rfl

private theorem sixth_gap_bits {i : ℕ} (hi : i < 39) :
    (274877906942 : ℕ).testBit i = false ↔ (r₆ + i).Prime := by
  have bits := mask_segment_prime_iff (a := 2983711637) (offset := 131033) (k := 39)
    (rows_ok 131072) (by decide) (by decide) (by decide) sixth_left_mask_ok (by decide) hi
  rw [sixth_gap_slice] at bits
  exact bits

theorem sixth_previous_prime : (r₆).Prime :=
  (sixth_gap_bits (i := 0) (by decide)).mp (by decide)

theorem sixth_no_prime_between (q : ℕ) (lower : r₆ < q) (upper : q < p₆) : ¬ q.Prime := by
  have masked : (List.range 37).all (fun i => (274877906942 : ℕ).testBit (i + 1)) = true := by
    decide
  let i := q - r₆ - 1
  have member : i ∈ List.range 37 := List.mem_range.mpr (by dsimp [i]; omega)
  have marked := List.all_eq_true.mp masked i member
  have index : r₆ + (i + 1) = q := by dsimp [i]; omega
  intro prime
  have primeAt : (r₆ + (i + 1)).Prime := by rwa [index]
  have unmarked := (sixth_gap_bits (i := i + 1) (by dsimp [i]; omega)).mpr primeAt
  exact (by decide : false ≠ true) (unmarked.symm.trans marked)

theorem sixth_previous_sum : primePrefix r₆ = 208955342350217937 := by
  have terminal := LowerFactors.Range.AfterSixth.terminal_prime
  have step := primePrefix_at_next terminal (r := r₆) (by decide) sixth_no_prime_between
  have endpoint : primePrefix p₆ = 208955345334060646 := by
    have eq : (primePrefix p₆ : ℤ) = 208955345334060646 :=
      (cast_primePrefix p₆).trans LowerFactors.Range.AfterSixth.sixth_bracket.2
    exact_mod_cast eq
  omega

theorem sixth_before_previous_sum : primePrefix (r₆ - 1) = 208955339366375266 := by
  have step := primePrefix_before sixth_previous_prime
  rw [sixth_previous_sum] at step
  omega

/-- Three is a square modulo eleven and eight is a nonsquare. -/
theorem sixth_old_residues :
    (8 * (y₆ - p₆ - r₆) + 1) % 11 = 3 ∧ (8 * primePrefix (r₆ - 1) + 1) % 11 = 8 := by
  rw [sixth_before_previous_sum]
  decide

/-- Two is a nonsquare modulo three and one is a square. -/
theorem sixth_recent_residues :
    (8 * (y₆ - p₆) + 1) % 3 = 2 ∧ (8 * primePrefix r₆ + 1) % 3 = 1 := by
  rw [sixth_previous_sum]
  decide

private theorem not_square_of_residue {n q a : ℕ} (qPos : 0 < q)
    (checked : (List.range q).all (fun j => decide ((j * j) % q ≠ a)) = true)
    (residue : n % q = a) : ¬ IsSquare n := by
  rintro ⟨s, eq⟩
  have member : s % q ∈ List.range q := List.mem_range.mpr (Nat.mod_lt s qPos)
  have check := of_decide_eq_true (List.all_eq_true.mp checked (s % q) member)
  exact check ((Nat.mul_mod s s q).symm.trans ((congrArg (· % q) eq.symm).trans residue))

theorem sixth_old_product_not_square :
    ¬ IsSquare ((8 * (y₆ - p₆ - r₆) + 1) * (8 * primePrefix (r₆ - 1) + 1)) := by
  apply not_square_of_residue (q := 11) (a := 2) (by decide) (by decide)
  rw [Nat.mul_mod, sixth_old_residues.1, sixth_old_residues.2]

theorem sixth_recent_product_not_square :
    ¬ IsSquare ((8 * (y₆ - p₆) + 1) * (8 * primePrefix r₆ + 1)) := by
  apply not_square_of_residue (q := 3) (a := 2) (by decide) (by decide)
  rw [Nat.mul_mod, sixth_recent_residues.1, sixth_recent_residues.2]

theorem sixth_matches_predecessors_false : ¬ matchesPredecessors y₆ p₆ r₆ :=
  fun h => sixth_old_product_not_square h.1

#print axioms sixth_previous_prime
#print axioms sixth_no_prime_between
#print axioms sixth_before_previous_sum
#print axioms sixth_old_residues
#print axioms sixth_recent_residues
#print axioms sixth_old_product_not_square
#print axioms sixth_recent_product_not_square
#print axioms sixth_matches_predecessors_false

end OMA.S_mo_212985.PrimeHistory
