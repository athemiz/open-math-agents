import Mathlib.Tactic

namespace OMA.S_mo_212985.TwoLogElimination

private theorem int_mul_small {n : ℤ} {z : ℝ} (hz : 0 < z)
    (small : |(n : ℝ) * z| < z) : n = 0 := by
  by_contra hn
  have one : (1 : ℤ) ≤ |n| := by
    rcases lt_or_gt_of_ne hn with neg | pos
    · rw [abs_of_neg neg]
      omega
    · rw [abs_of_pos pos]
      omega
  have bound : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast one
  rw [abs_mul, abs_of_pos hz] at small
  nlinarith

/-- Eliminate the second logarithm when two positive ratios are close to one
at the stated different scales. All four exponents may have either sign. -/
theorem no_two_log_ratios {f v l r : ℝ} {u b w a : ℤ}
    (hf : f = (u : ℝ)*l + (b : ℝ)*r) (hv : v = (w : ℝ)*l + (a : ℝ)*r)
    (hf_pos : 0 < f) (hv_pos : 0 < v) (hv_small : v < l)
    (combination : |(a : ℝ)*f-(b : ℝ)*v| < l)
    (separation : |(a : ℝ)| * f < v) : False := by
  have identity : (a : ℝ)*f-(b : ℝ)*v = ((a*u-b*w : ℤ) : ℝ)*l := by
    rw [hf, hv]
    push_cast
    ring
  have hz : a*u-b*w = 0 := int_mul_small (hv_pos.trans hv_small) (identity ▸ combination)
  rw [hz] at identity
  simp at identity
  have equal : (a : ℝ)*f = (b : ℝ)*v := by linarith
  have b0 : b = 0 := by
    apply int_mul_small hv_pos
    rw [← equal, abs_mul, abs_of_pos hf_pos]
    exact separation
  rw [b0] at equal
  simp at equal
  have a0 : (a : ℝ) = 0 := by exact_mod_cast equal.resolve_right (ne_of_gt hf_pos)
  rw [a0] at hv
  simp at hv
  have w0 : w = 0 := int_mul_small (hv_pos.trans hv_small) (by
    rw [← hv, abs_of_pos hv_pos]
    exact hv_small)
  rw [w0] at hv
  simp at hv
  exact (ne_of_gt hv_pos) hv

#print axioms no_two_log_ratios

end OMA.S_mo_212985.TwoLogElimination
