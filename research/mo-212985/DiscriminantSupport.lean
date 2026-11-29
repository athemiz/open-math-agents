import Mathlib.Data.Nat.Prime.Basic
import Lean.Elab.Tactic.Omega

namespace OMA.S_mo_212985.DiscriminantSupport

/-- The product of the factors in the discriminant support at the cut
with terminal prime `p`, triangular index `t`, and nonprime cut `b`. -/
def supportProduct (p t b : ℕ) : ℕ :=
  2 * t * (t + 1) * b * (b + 1) * p * (p + 1) *
    (b - t) * (b + t + 1) * (p - t) * (p + t + 1) * (p - b) * (p + b + 1)

private theorem larger_prime_factor {p q t b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (order : p < q)
    (indexPositive : 0 < t) (indexBelowCut : t < b) (scale : 4 * b < p)
    (divides : q ∣ supportProduct p t b) :
    q = p + t + 1 ∨ q = p + b + 1 := by
  have oldOdd : p % 2 = 1 := hp.mod_two_eq_one_iff_ne_two.mpr (by omega)
  have newOdd : q % 2 = 1 := hq.mod_two_eq_one_iff_ne_two.mpr (by omega)
  simp only [supportProduct, hq.dvd_mul, or_assoc] at divides
  rcases divides with factor | factor | factor | factor | factor | factor | factor |
    factor | factor | factor | factor | factor | factor
  all_goals
    have equal := Nat.eq_of_dvd_of_lt_two_mul (by omega) factor (by omega)
    omega

private theorem smaller_prime_factor {p q s c : ℕ}
    (order : p < q) (hp : p.Prime)
    (indexPositive : 0 < s) (indexBelowCut : s < c) (scale : 4 * c < q)
    (oldSize : 8 < p) (newSize : q + c + 1 < 2 * p)
    (divides : p ∣ supportProduct q s c) :
    q - p = s ∨ q - p = c := by
  simp only [supportProduct, hp.dvd_mul, or_assoc] at divides
  rcases divides with factor | factor | factor | factor | factor | factor | factor |
    factor | factor | factor | factor | factor | factor
  all_goals
    have equal := Nat.eq_of_dvd_of_lt_two_mul (by omega) factor (by omega)
    omega

/-- Mutual divisibility forces the prime gap to be a forward factor offset
at the earlier cut and a backward factor offset at the later cut. -/
theorem mutual_support_gap {p q t b s c : ℕ}
    (hp : p.Prime) (hq : q.Prime) (order : p < q)
    (ht : 0 < t) (htb : t < b) (hs : 0 < s) (hsc : s < c)
    (oldScale : 4 * b < p) (newScale : 4 * c < q)
    (oldDiv : q ∣ supportProduct p t b) (newDiv : p ∣ supportProduct q s c) :
    (q - p = t + 1 ∨ q - p = b + 1) ∧
      (q - p = s ∨ q - p = c) ∧ s ≤ b + 1 := by
  have largeFactor := larger_prime_factor hp hq order ht htb oldScale oldDiv
  have upper : q ≤ p + b + 1 := by
    rcases largeFactor with h | h <;> omega
  have forward : q - p = t + 1 ∨ q - p = b + 1 := by
    rcases largeFactor with h | h <;> omega
  have backward := smaller_prime_factor order hp hs hsc newScale (by omega) (by omega) newDiv
  refine ⟨forward, backward, ?_⟩
  rcases forward with forward | forward <;> rcases backward with backward | backward <;> omega

#print axioms mutual_support_gap

end OMA.S_mo_212985.DiscriminantSupport
