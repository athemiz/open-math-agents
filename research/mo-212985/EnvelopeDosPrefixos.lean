import Mathlib.Data.Int.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

namespace OMA.S_mo_212985.PrefixEnvelope

/-- The total excess after subtracting the minimal arithmetic progression
is sum, with quotient a and remainder b by the combined length. The integer
c separates the entries in the two monotone pieces. -/
theorem prefix_range_iff {u v a b cap sum z : ℤ}
    (hu : 0 < u) (hv : 0 < v) (ha : 0 ≤ a) (hcap : a ≤ cap)
    (hb : 0 ≤ b) (small : b < u + v) (total : sum = (u + v) * a + b)
    (capacity : sum ≤ (u + v) * cap) :
    (max 0 (sum - v * cap) ≤ z ∧ z ≤ u * a + max 0 (b - v)) ↔
    ∃ c : ℤ, 0 ≤ c ∧ c ≤ cap ∧ 0 ≤ z ∧ z ≤ u * c ∧
      v * c ≤ sum - z ∧ sum - z ≤ v * cap := by
  have form : sum = u * a + v * a + b := by rw [total]; ring
  constructor
  · rintro ⟨lo, hi⟩
    have nonneg := (max_le_iff.mp lo).1
    have tailcap := (max_le_iff.mp lo).2
    by_cases first : z ≤ u * a
    · exact ⟨a, ha, hcap, nonneg, first, by omega, by omega⟩
    · have more : 0 < b - v := by
        by_contra! contrary
        rw [max_eq_left contrary] at hi
        omega
      rw [max_eq_right more.le] at hi
      have space : a < cap := by
        by_contra! rev
        have same : a = cap := le_antisymm hcap rev
        rw [← same, total] at capacity
        omega
      refine ⟨a+1, by omega, by omega, nonneg, ?_, ?_, by omega⟩
      · rw [mul_add, mul_one]
        omega
      · rw [mul_add, mul_one]
        omega
  · rintro ⟨c, _, _, nonneg, left, right, tailcap⟩
    refine ⟨max_le nonneg (by omega), ?_⟩
    by_cases smaller : c ≤ a
    · have le := mul_le_mul_of_nonneg_left smaller hu.le
      have : 0 ≤ max 0 (b-v) := le_max_left _ _
      omega
    · have le := mul_le_mul_of_nonneg_left (show a+1 ≤ c by omega) hv.le
      rw [mul_add, mul_one] at le
      have : b-v ≤ max 0 (b-v) := le_max_right _ _
      omega

#print axioms prefix_range_iff

/-- The aggregate test applies to every actual ordered sequence of integer
residuals. The value at the first position of the right part separates them. -/
theorem monotone_prefix_bounds {u v : ℕ} {a b cap total z : ℤ} {f : ℕ → ℤ}
    (hu : 0 < u) (hv : 0 < v) (mon : Monotone f)
    (entry : ∀ i, i < u+v → 0 ≤ f i ∧ f i ≤ cap)
    (leftSum : z = ∑ i ∈ Finset.range u, f i)
    (allSum : total = ∑ i ∈ Finset.range (u+v), f i)
    (ha : 0 ≤ a) (hcap : a ≤ cap) (hb : 0 ≤ b) (small : b < (u:ℤ)+v)
    (division : total = ((u:ℤ)+v)*a+b) (capacity : total ≤ ((u:ℤ)+v)*cap) :
    max 0 (total-(v:ℤ)*cap) ≤ z ∧ z ≤ (u:ℤ)*a + max 0 (b-v) := by
  apply (prefix_range_iff (by exact_mod_cast hu) (by exact_mod_cast hv) ha hcap hb
    small division capacity).2
  have pivot := entry u (by omega)
  have split : total = z + ∑ i ∈ Finset.range v, f (u+i) := by
    rw [allSum, leftSum, Finset.sum_range_add]
  have rightSum : total - z = ∑ i ∈ Finset.range v, f (u+i) := by omega
  refine ⟨f u, pivot.1, pivot.2, ?_, ?_, ?_, ?_⟩
  · rw [leftSum]
    exact Finset.sum_nonneg fun i hi => (entry i (by
      have := Finset.mem_range.mp hi
      omega)).1
  · rw [leftSum]
    calc
      _ ≤ ∑ _i ∈ Finset.range u, f u :=
        Finset.sum_le_sum fun _i hi => mon (Finset.mem_range.mp hi).le
      _ = _ := by simp
  · rw [rightSum]
    calc
      _ = ∑ _i ∈ Finset.range v, f u := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => mon (by omega : u ≤ u+i)
  · rw [rightSum]
    calc
      _ ≤ ∑ _i ∈ Finset.range v, cap :=
        Finset.sum_le_sum fun i hi => (entry (u+i) (by
          have := Finset.mem_range.mp hi
          omega)).2
      _ = _ := by simp

#print axioms monotone_prefix_bounds

end OMA.S_mo_212985.PrefixEnvelope
