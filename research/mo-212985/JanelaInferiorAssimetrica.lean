import JanelaDoPrimeiroModulo

namespace OMA.S_mo_212985.FirstModulusWindow

open Progress

/-- Below the first cutoff B, the triangular distance and the cutoff excess
have opposite signs in the tested residue. -/
theorem eq_of_dvd_in_lower_window {p B n a : ℕ} {Y U : ℤ}
    (modulus : B < p) (side : a ≤ B)
    (lower : 0 ≤ total B - (Y + U))
    (upper : total B - (Y + U) < (B : ℤ))
    (difference : total a - total n = U)
    (window : (B - a) * B ≤ p)
    (modular : (p : ℤ) ∣ total n - Y) :
    a = B ∧ total n = Y ∧ total B = Y + U := by
  let k : ℤ := (B : ℤ) - a
  have k_nonneg : 0 ≤ k := by dsimp [k]; omega
  have large : (B : ℤ) < p := by exact_mod_cast modulus
  have limit : k * (B : ℤ) ≤ p := by
    have bound : (((B - a) * B : ℕ) : ℤ) ≤ p := by exact_mod_cast window
    simpa only [k, Nat.cast_mul, Nat.cast_sub side] using bound
  have twice_gap : 2 * (total B - total a) = k * ((B : ℤ) + a + 1) := by
    dsimp [k]
    nlinarith only [twice_total B, twice_total a]
  have gap_nonneg : 0 ≤ total B - total a := by
    have product := mul_nonneg k_nonneg (show 0 ≤ (B : ℤ) + a + 1 by positivity)
    linarith only [product, twice_gap]
  have exact_gap : 2 * (total B - total a) = 2 * k * (B : ℤ) - k * (k - 1) := by
    rw [twice_gap]
    dsimp [k]
    ring
  have gap_lt : total B - total a < (p : ℤ) := by
    by_cases small : k ≤ 1
    · rcases (show k = 0 ∨ k = 1 by omega) with zero | one
      · rw [zero] at exact_gap
        omega
      · rw [one] at exact_gap
        linarith only [exact_gap, large]
    · have correction := mul_pos (show 0 < k by omega) (show 0 < k - 1 by omega)
      nlinarith only [limit, exact_gap, correction]
  have abs_lt_modulus : |total a - (Y + U)| < (p : ℤ) := by
    rw [abs_lt]
    omega
  have residue : (p : ℤ) ∣ total a - (Y + U) := by
    rwa [show total a - (Y + U) = total n - Y by linarith only [difference]]
  have hit : total a = Y + U :=
    sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd residue abs_lt_modulus)
  have cutoff : a = B := by
    by_contra distinct
    have k_ge : 0 ≤ k - 1 := by dsimp [k]; omega
    have product := mul_nonneg k_ge (show 0 ≤ (B : ℤ) + a by positivity)
    dsimp [k] at product twice_gap
    nlinarith only [product, twice_gap, hit, upper]
  exact ⟨cutoff, by linarith only [hit, difference], cutoff ▸ hit⟩

/-- Apply the same lower window directly to the quartic test modulo p. -/
theorem eq_of_quartic_dvd_in_lower_window {p B n a : ℕ} {Y U h : ℤ}
    (prime : p.Prime) (odd : p ≠ 2) (h_unit : ¬ (p : ℤ) ∣ h)
    (shift : h = (a : ℤ) - n)
    (modulus : B < p) (side : a ≤ B)
    (lower : 0 ≤ total B - (Y + U))
    (upper : total B - (Y + U) < (B : ℤ))
    (difference : total a - total n = U)
    (window : (B - a) * B ≤ p)
    (modular : (p : ℤ) ∣ h ^ 4 - (8 * Y + 4 * U + 1) * h ^ 2 + 4 * U ^ 2) :
    a = B ∧ total n = Y ∧ total B = Y + U :=
  eq_of_dvd_in_lower_window modulus side lower upper difference window
    ((triangular_dvd_iff_quartic prime odd h_unit shift difference).mpr modular)

#print axioms eq_of_dvd_in_lower_window
#print axioms eq_of_quartic_dvd_in_lower_window

end OMA.S_mo_212985.FirstModulusWindow
