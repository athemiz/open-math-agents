import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

namespace OMA.S_mo_212985.CrossedPrimePrefixes

/-- The two diagonals of the rectangle of sums differ by the last prime
times the lower prime sum. -/
theorem crossed_difference (p Y U : ℤ) :
    (Y - p) * (Y - U) - Y * (Y - U - p) = p * U := by ring

/-- The terminal prime cancels from the sum of the two roots. -/
theorem extract_terminal_prime {p R x y : ℕ} (prime : p.Prime)
    (positive : 0 < y - x) (small : y - x < p)
    (identity : (y - x) * (y + x) = p * R) :
    p ∣ y + x ∧ ((y + x) / p) * (y - x) = R := by
  have dvd_prod : p ∣ (y - x) * (y + x) := identity ▸ dvd_mul_right p R
  have absent : ¬p ∣ y - x := by
    intro hd
    have bound := Nat.le_of_dvd positive hd
    omega
  have divides := (prime.dvd_mul.mp dvd_prod).resolve_left absent
  refine ⟨divides, Nat.eq_of_mul_eq_mul_left prime.pos ?_⟩
  calc
    p * (((y + x) / p) * (y - x)) = (p * ((y + x) / p)) * (y - x) := by rw [Nat.mul_assoc]
    _ = (y + x) * (y - x) := by rw [Nat.mul_div_cancel' divides]
    _ = p * R := by rw [Nat.mul_comm, identity]

private theorem scaled_gap {a b K c : ℕ} (hc : 0 < c)
    (upper : a * c < 2 * (b * c)) (bound : b ≤ K) : b * c ≤ K * (2 * (b * c) - a * c) := by
  have upper' : a < 2 * b := by
    apply (Nat.mul_lt_mul_right hc).mp
    simpa only [Nat.mul_assoc] using upper
  have shifted : a + 1 ≤ 2 * b := by omega
  have h := Nat.mul_le_mul_right c shifted
  simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at h
  have gap : c ≤ 2 * (b * c) - a * c := by omega
  exact (Nat.mul_le_mul_right c bound).trans (Nat.mul_le_mul_left K gap)

/-- If `1 < A/B < 2` and `K` bounds the product left after removing
powers of the same base from both factors, then `B ≤ K * (2*B - A)`.
The last inequality is the integer form of `K ≥ 1 / (2 - A/B)`. -/
theorem cofactor_gap {ell a₀ b₀ i j K : ℕ} (base : 0 < ell)
    (a₀pos : 0 < a₀) (b₀pos : 0 < b₀) (cofactor : a₀ * b₀ ≤ K)
    (lower : b₀ * ell ^ j < a₀ * ell ^ i) (upper : a₀ * ell ^ i < 2 * (b₀ * ell ^ j)) :
    b₀ * ell ^ j ≤ K * (2 * (b₀ * ell ^ j) - a₀ * ell ^ i) := by
  have aK : a₀ ≤ K := (Nat.le_mul_of_pos_right _ b₀pos).trans cofactor
  have bK : b₀ ≤ K := (Nat.le_mul_of_pos_left _ a₀pos).trans cofactor
  rcases le_total i j with hij | hji
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
    have eq : b₀ * ell ^ (i + k) = (b₀ * ell ^ k) * ell ^ i := by rw [pow_add]; ring
    rw [eq] at lower upper ⊢
    have pos : 0 < ell ^ i := pow_pos base _
    have bK' : b₀ * ell ^ k ≤ K := ((Nat.mul_lt_mul_right pos).mp lower).le.trans aK
    exact scaled_gap pos upper bK'
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hji
    have eq : a₀ * ell ^ (j + k) = (a₀ * ell ^ k) * ell ^ j := by rw [pow_add]; ring
    rw [eq] at upper ⊢
    exact scaled_gap (pow_pos base _) upper bK

/-- The strict bound `7/4 < A/B` forces the cofactor to be at least five. -/
theorem cofactor_at_least_five {ell a₀ b₀ i j K : ℕ} (base : 0 < ell)
    (a₀pos : 0 < a₀) (b₀pos : 0 < b₀) (cofactor : a₀ * b₀ ≤ K)
    (lower : 7 * (b₀ * ell ^ j) < 4 * (a₀ * ell ^ i))
    (upper : a₀ * ell ^ i < 2 * (b₀ * ell ^ j)) : 5 ≤ K := by
  have first : b₀ * ell ^ j < a₀ * ell ^ i := by omega
  have gap := cofactor_gap base a₀pos b₀pos cofactor first upper
  by_contra! small
  have bound : K ≤ 4 := by omega
  have last := gap.trans (Nat.mul_le_mul_right (2 * (b₀ * ell ^ j) - a₀ * ell ^ i) bound)
  omega

#print axioms crossed_difference
#print axioms extract_terminal_prime
#print axioms cofactor_gap
#print axioms cofactor_at_least_five

end OMA.S_mo_212985.CrossedPrimePrefixes
