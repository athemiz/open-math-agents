import Mathlib.Tactic
import Mathlib.Data.Nat.ModEq

namespace MO212985.ComplementFactors

private theorem gcd_scaled_cofactors {H K j i D E : ℕ}
    (cop : K.Coprime H) (hD : D ≡ K * j [MOD H]) (hE : E ≡ K * i [MOD H]) :
    H.gcd (D * E) = H.gcd (j * i) := by
  have cong := (hD.mul hE).gcd_eq
  rw [Nat.gcd_comm (D * E), Nat.gcd_comm (K * j * (K * i))] at cong
  calc
    H.gcd (D * E) = H.gcd (K * j * (K * i)) := cong
    _ = H.gcd (K * (K * (j * i))) := by ring_nf
    _ = H.gcd (j * i) := by rw [cop.gcd_mul_left_cancel_right, cop.gcd_mul_left_cancel_right]

/-- When `K` divides the smaller upper factor, the common small part is the gcd
with the product of the two small quotients `j` and `j + k`. -/
theorem shared_part_left {h H J D E K j k : ℕ} (div : H ∣ h)
    (cop : K.Coprime H) (rel : E + h = D + J) (hj : D = K * j) (hk : J = K * k) :
    H.gcd (D * E) = H.gcd (j * (j + k)) := by
  have hE := div.zero_modEq_nat.add_left E
  rw [add_zero, rel, hj, hk, ← Nat.mul_add] at hE
  exact gcd_scaled_cofactors cop (by rw [hj]) hE

/-- When `K` divides the larger upper factor, write its quotient as `k + i`.
The common small part is the gcd with the product `(k + i) * i`. -/
theorem shared_part_right {h H J D E K i k : ℕ} (div : H ∣ h)
    (cop : K.Coprime H) (rel : E + h = D + J) (hi : E = K * (k + i)) (hk : J = K * k) :
    H.gcd (D * E) = H.gcd ((k + i) * i) := by
  have hD : D = K * i + h := by
    rw [hi, hk, Nat.mul_add] at rel
    omega
  have cong := div.modEq_zero_nat.add_left (K * i)
  rw [add_zero, ← hD] at cong
  rw [Nat.mul_comm D E]
  exact gcd_scaled_cofactors cop (by rw [hi]) cong

private theorem odd_factor_preserves_parity {r : ℤ} (hr : r % 2 = 1) (a : ℤ) :
    (a * r) % 2 = a % 2 := by rw [Int.mul_emod, hr]; omega

/-- With odd divisors and odd dilations, the difference of scaled cofactors
cannot lie strictly within distance one of the even integer `2*k*l`. -/
theorem no_dilated_cofactor_gap {a b D E r s t k l : ℤ} (hD : D = a * r) (hE : E = b * s)
    (hr : r % 2 = 1) (hs : s % 2 = 1) (hk : k % 2 = 1) (hl : l % 2 = 1)
    (dist : E - D = 2 * t + 1) :
    ¬ (-1 < k * b - l * a - 2 * k * l ∧ k * b - l * a - 2 * k * l < 1) := by
  have hd : D % 2 = a % 2 := hD.symm ▸ odd_factor_preserves_parity hr a
  have he : E % 2 = b % 2 := hE.symm ▸ odd_factor_preserves_parity hs b
  have hkb : (k * b) % 2 = b % 2 := by rw [mul_comm]; exact odd_factor_preserves_parity hk b
  have hla : (l * a) % 2 = a % 2 := by rw [mul_comm]; exact odd_factor_preserves_parity hl a
  have hkl : (2 * k * l) % 2 = 0 := by rw [mul_assoc, Int.mul_emod]; simp
  intro ⟨lo, hi⟩
  have gap : k * b - l * a = 2 * k * l := by omega
  have same := congrArg (· % 2) gap
  rw [Int.sub_emod, hkb, hla, hkl] at same
  omega

/-- The corresponding gap between 1 and 3 for undilated factors. -/
theorem no_middle_cofactor_gap {a b D E r s t : ℤ} (hD : D = a * r) (hE : E = b * s)
    (hr : r % 2 = 1) (hs : s % 2 = 1) (dist : E - D = 2 * t + 1) :
    ¬ (1 < b - a ∧ b - a < 3) := by
  have gap := no_dilated_cofactor_gap hD hE hr hs (k := 1) (l := 1) (by decide) (by decide) dist
  intro ⟨lo, hi⟩
  apply gap
  constructor <;> omega

#print axioms shared_part_left
#print axioms shared_part_right
#print axioms no_middle_cofactor_gap
#print axioms no_dilated_cofactor_gap

end MO212985.ComplementFactors
