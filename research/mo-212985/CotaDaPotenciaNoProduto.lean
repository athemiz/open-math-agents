import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace OMA.S_mo_212985

private theorem rpow_then_pow {x : ℝ} (hx : 0 ≤ x) (a : ℝ) (b c : ℕ)
    (exponents : a * (b : ℝ) = (c : ℝ)) : (x ^ a) ^ b = x ^ c := by
  rw [← Real.rpow_mul_natCast hx, exponents, Real.rpow_natCast]

private theorem product_bound_from_base {Q y h R : ℝ}
    (hQ : 0 ≤ Q) (hh : 0 ≤ h) (hR : 0 ≤ R)
    (product : Q ≤ h ^ 4 * R ^ 4) (base : h ^ 2 * R ^ (3 / 2 : ℝ) / 32 ≤ y)
    (factor : R ^ 2 ≤ (16 : ℝ) ^ 12 * h ^ 4) : Q ^ 5 ≤ (512 * y) ^ 12 := by
  have scaled : 16 * (h ^ 2 * R ^ (3 / 2 : ℝ)) ≤ 512 * y := by
    linarith only [base]
  calc
    Q ^ 5 ≤ (h ^ 4 * R ^ 4) ^ 5 := pow_le_pow_left₀ hQ product _
    _ = R ^ 2 * (h ^ 20 * R ^ 18) := by ring
    _ ≤ ((16 : ℝ) ^ 12 * h ^ 4) * (h ^ 20 * R ^ 18) :=
      mul_le_mul_of_nonneg_right factor (mul_nonneg (pow_nonneg hh _) (pow_nonneg hR _))
    _ = (16 * (h ^ 2 * R ^ (3 / 2 : ℝ))) ^ 12 := by
      rw [mul_pow, mul_pow, rpow_then_pow hR (3 / 2) 12 18 (by norm_num)]
      ring
    _ ≤ (512 * y) ^ 12 := pow_le_pow_left₀ (by positivity) scaled _

/-- Algebraic step for the exponent bound. The first two branches compare `h²`
and `R`. The other branches assume the stronger lower bound on `y` or a
bounded `R`. The product bound and the lower bounds are hypotheses. -/
theorem product_five_le_scaled_twelve {Q y h R : ℝ}
    (hQ : 0 ≤ Q) (hh : 1 ≤ h) (hR : 0 ≤ R)
    (product : Q ≤ h ^ 4 * R ^ 4) (base : h ^ 2 * R ^ (3 / 2 : ℝ) / 32 ≤ y)
    (cases : R ≤ h ^ 2 ∨
      (h ^ 2 ≤ R ∧ h ^ (3 / 2 : ℝ) * R ^ (7 / 4 : ℝ) / 512 ≤ y) ∨
      h ^ 2 * R ^ (5 / 3 : ℝ) / 64 ≤ y ∨ R ≤ 65536) :
    Q ^ 5 ≤ (512 * y) ^ 12 := by
  have hh₀ : 0 ≤ h := by linarith only [hh]
  have upper : Q ^ 5 ≤ h ^ 20 * R ^ 20 := calc
    Q ^ 5 ≤ (h ^ 4 * R ^ 4) ^ 5 := pow_le_pow_left₀ hQ product _
    _ = h ^ 20 * R ^ 20 := by ring
  have h4 : (1 : ℝ) ≤ h ^ 4 := one_le_pow₀ hh
  rcases cases with large | ⟨small, lower⟩ | stronger | bounded
  · apply product_bound_from_base hQ hh₀ hR product base
    calc
      R ^ 2 ≤ (h ^ 2) ^ 2 := pow_le_pow_left₀ hR large _
      _ = h ^ 4 := by ring
      _ ≤ (16 : ℝ) ^ 12 * h ^ 4 := le_mul_of_one_le_left (by positivity) (by norm_num)
  · have scaled : h ^ (3 / 2 : ℝ) * R ^ (7 / 4 : ℝ) ≤ 512 * y := by
      linarith only [lower]
    calc
      Q ^ 5 ≤ h ^ 20 * R ^ 20 := upper
      _ = h ^ 2 * (h ^ 18 * R ^ 20) := by ring
      _ ≤ R * (h ^ 18 * R ^ 20) := mul_le_mul_of_nonneg_right small (by positivity)
      _ = (h ^ (3 / 2 : ℝ) * R ^ (7 / 4 : ℝ)) ^ 12 := by
        rw [mul_pow, rpow_then_pow hh₀ (3 / 2) 12 18 (by norm_num),
          rpow_then_pow hR (7 / 4) 12 21 (by norm_num)]
        ring
      _ ≤ (512 * y) ^ 12 := pow_le_pow_left₀ (by positivity) scaled _
  · have scaled : 8 * (h ^ 2 * R ^ (5 / 3 : ℝ)) ≤ 512 * y := by
      linarith only [stronger]
    have factor : (1 : ℝ) ≤ (8 : ℝ) ^ 12 * h ^ 4 := calc
      _ ≤ (8 : ℝ) ^ 12 := by norm_num
      _ ≤ (8 : ℝ) ^ 12 * h ^ 4 := le_mul_of_one_le_right (by positivity) h4
    calc
      Q ^ 5 ≤ h ^ 20 * R ^ 20 := upper
      _ = 1 * (h ^ 20 * R ^ 20) := by rw [one_mul]
      _ ≤ ((8 : ℝ) ^ 12 * h ^ 4) * (h ^ 20 * R ^ 20) :=
        mul_le_mul_of_nonneg_right factor (by positivity)
      _ = (8 * (h ^ 2 * R ^ (5 / 3 : ℝ))) ^ 12 := by
        rw [mul_pow, mul_pow, rpow_then_pow hR (5 / 3) 12 20 (by norm_num)]
        ring
      _ ≤ (512 * y) ^ 12 := pow_le_pow_left₀ (by positivity) scaled _
  · apply product_bound_from_base hQ hh₀ hR product base
    calc
      R ^ 2 ≤ (65536 : ℝ) ^ 2 := pow_le_pow_left₀ hR bounded _
      -- Integer powers express the comparison `65536^(1/6) < 8`.
      _ ≤ (8 : ℝ) ^ 12 := (show (65536 : ℝ) ^ 2 < (8 : ℝ) ^ 12 by norm_num).le
      _ ≤ (16 : ℝ) ^ 12 := by norm_num
      _ ≤ (16 : ℝ) ^ 12 * h ^ 4 := le_mul_of_one_le_right (by positivity) h4

end OMA.S_mo_212985

#print axioms OMA.S_mo_212985.product_five_le_scaled_twelve
