import PrimeHistoryData
import HistoryClass

namespace OMA.S_mo_212985.PrimeHistory

open FourthMeissel

/-- A predicted discriminant after removing a specified total from the target. -/
def predicted (target removed : ℕ) : ℕ := 8 * (target - removed) + 1

/-- Compare both preceding discriminants at two possible targets in the same prime jump. -/
def sameHistory (x y p r : ℕ) : Prop :=
  IsSquare (predicted x (p + r) * predicted y (p + r)) ∧
  IsSquare (predicted x p * predicted y p)

private theorem ordered_history {x y p r : ℕ} (positive : 0 < r) (size : p + r ≤ x)
    (order : x < y) (delta : y - x ≤ p) (prior : r ≤ p)
    (enough : 32 * p^3 ≤ (predicted x (p + r))^2) : ¬sameHistory x y p r := by
  let a := predicted x (p + r)
  let e := y - x
  have oddA : Odd a := by
    refine ⟨4 * (x - (p + r)), ?_⟩
    dsimp [a, predicted]
    omega
  have sc : 32 * e ^ 2 * r ≤ a ^ 2 := by
    calc
      32 * e ^ 2 * r ≤ 32 * p ^ 2 * p := by
        apply Nat.mul_le_mul _ prior
        exact Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left delta 2)
      _ = 32 * p ^ 3 := by ring
      _ ≤ a ^ 2 := enough
  have rule := HistoryClass.square_products_obstruction oddA (show 0 < e by dsimp [e]; omega)
    positive sc
  have atSecond : predicted y (p + r) = a + 8 * e := by dsimp [a,e,predicted]; omega
  have firstNear : predicted x p = a + 8 * r := by dsimp [a,predicted]; omega
  have secondNear : predicted y p = a + 8 * r + 8 * e := by dsimp [a,e,predicted]; omega
  simpa only [sameHistory, atSecond, firstNear, secondNear] using rule

/-- Every target in this prime gap has its own pair of preceding square classes. -/
theorem sameHistory_iff {x y p r S : ℕ} (positive : 0 < r) (prior : r ≤ p)
    (px : S - p < x) (py : S - p < y) (xS : x ≤ S) (yS : y ≤ S)
    (growth : 32 * p ^ 3 ≤ (8 * (S - 3 * p) + 1)^2) : sameHistory x y p r ↔ x = y := by
  have large : 3 * p < S := by
    by_contra! le
    rw [Nat.sub_eq_zero_of_le le] at growth
    have hp : 1 ≤ p ^ 3 := Nat.one_le_pow _ _ (by omega)
    omega
  have bounds (z : ℕ) (above : S - p < z) :
      p + r ≤ z ∧ 32 * p ^ 3 ≤ (predicted z (p + r))^2 := by
    refine ⟨by omega, growth.trans (Nat.pow_le_pow_left ?_ 2)⟩
    unfold predicted
    omega
  constructor
  · intro hit
    rcases lt_trichotomy x y with lt | eq | gt
    · obtain ⟨size,enough⟩ := bounds x px
      exact False.elim (ordered_history positive size lt (by omega) prior enough hit)
    · exact eq
    · obtain ⟨size,enough⟩ := bounds y py
      have reverse : sameHistory y x p r := by
        simpa only [sameHistory, Nat.mul_comm] using hit
      exact False.elim (ordered_history positive size gt (by omega) prior enough reverse)
  · rintro rfl
    exact ⟨⟨_,rfl⟩, ⟨_,rfl⟩⟩

/-- Membership in the original prime-prefix set can be tested at two strictly earlier prefixes. -/
theorem mem_iff_history_of_growth {y p r : ℕ} (pPrime : p.Prime) (rPrime : r.Prime)
    (rp : r < p) (gap : ∀ q : ℕ, r < q → q < p → ¬ q.Prime)
    (lower : primePrefix r < y) (upper : y ≤ primePrefix p)
    (growth : 32 * p ^ 3 ≤ (8 * (primePrefix p - 3 * p) + 1)^2) :
    (y : ℤ) ∈ primeSums ↔ matchesPredecessors y p r := by
  have jump := primePrefix_at_next pPrime rp gap
  have before := primePrefix_before rPrime
  have iff := sameHistory_iff (x := y) (y := primePrefix p) (S := primePrefix p)
    rPrime.pos rp.le (by omega) (by have := pPrime.pos; omega) upper (by omega) growth
  rw [mem_primeSums_in_jump pPrime gap lower upper, ← iff]
  have far : primePrefix p - (p + r) = primePrefix (r - 1) := by omega
  have near : primePrefix p - p = primePrefix r := by omega
  simp only [sameHistory, matchesPredecessors, predicted, far, near, Nat.sub_sub]

#print axioms sameHistory_iff
#print axioms mem_iff_history_of_growth

end OMA.S_mo_212985.PrimeHistory
