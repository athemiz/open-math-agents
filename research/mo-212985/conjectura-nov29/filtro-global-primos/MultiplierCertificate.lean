import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Tactic

namespace PrefixSums.MultiplierCertificate

/-- The wider drift inequality forces the reduced rational onto the continued fraction. -/
theorem drift_forces_convergent (r : ℚ) {A a : ℝ} {n : ℕ}
    (ha : 3 < a) (hn : 0 < n) (hden : r.den ≤ n)
    (hwide : 0 < (n : ℝ)^2 * (A - a * (r : ℝ)))
    (hsmall : (n : ℝ)^2 * (A - a * (r : ℝ)) < 1 / 6) :
    (r : ℝ) < A / a ∧ ∃ i, r = (A / a).convergent i := by
  have ha' : 0 < a := by linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hd' : (r.den : ℝ) ≤ n := by exact_mod_cast hden
  have hdpos : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have hpos : 0 < A - a * (r : ℝ) := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h)) hwide
  have hlower : (r : ℝ) < A / a := by
    apply (lt_div_iff₀ ha').2
    linarith only [hpos]
  refine ⟨hlower, Real.exists_rat_eq_convergent ?_⟩
  rw [abs_of_pos (sub_pos.mpr hlower)]
  have hprod : 0 < 2 * (r.den : ℝ)^2 := by positivity
  apply (lt_div_iff₀ hprod).2
  have hrewrite : A / a - (r : ℝ) = (A - a * (r : ℝ)) / a := by
    field_simp
  rw [hrewrite, div_mul_eq_mul_div]
  apply (div_lt_iff₀ ha').2
  have hsq : (r.den : ℝ)^2 ≤ (n : ℝ)^2 := by gcongr
  have hmul := mul_le_mul_of_nonneg_right hsq hpos.le
  nlinarith only [hmul, hsmall, ha]

/-- Exact outward integer-square-root bounds, including the strict inequalities. -/
theorem multiplier_bounds {scale low high g q first last : ℕ} {scaledQuality : ℝ}
    (hlo : 0 < low) (hhi : 0 < high) (hq : 0 < q) (hfirst : 0 < first)
    (lower : (low : ℝ) ≤ scaledQuality) (upper : scaledQuality ≤ high)
    (widelow : (scale : ℝ) / 8 < (g : ℝ)^2 * scaledQuality)
    (widehigh : (g : ℝ)^2 * scaledQuality < (scale : ℝ) / 6)
    (nin : first ≤ g * q) (nout : g * q ≤ last) :
    max ((first - 1) / q + 1) ((scale / (8 * high)).sqrt + 1) ≤ g ∧
    g ≤ min (last / q) (((scale - 1) / (6 * low)).sqrt) := by
  have hwideLow := mul_le_mul_of_nonneg_left upper (sq_nonneg (g : ℝ))
  have hwideHigh := mul_le_mul_of_nonneg_left lower (sq_nonneg (g : ℝ))
  have low' : scale < g^2 * (8 * high) := by
    exact_mod_cast (show (scale : ℝ) < (g : ℝ)^2 * (8 * (high : ℝ)) by
      nlinarith only [widelow, hwideLow])
  have high' : g^2 * (6 * low) < scale := by
    exact_mod_cast (show (g : ℝ)^2 * (6 * (low : ℝ)) < (scale : ℝ) by
      nlinarith only [widehigh, hwideHigh])
  have hlo' : 0 < 6 * low := by omega
  have hhi' : 0 < 8 * high := by omega
  refine ⟨max_le ?_ ?_, le_min ?_ ?_⟩
  · exact Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul hq).2 (by omega))
  · exact Nat.succ_le_of_lt (Nat.sqrt_lt'.2 ((Nat.div_lt_iff_lt_mul hhi').2 low'))
  · exact (Nat.le_div_iff_mul_le hq).2 nout
  · exact Nat.le_sqrt'.2 ((Nat.le_div_iff_mul_le hlo').2 (by omega))

/-- One-sided directed gaps reject a candidate even if the opposite gap is negative. -/
theorem reject_of_signed_gaps {scale center scaledQuality : ℝ}
    {g n : ℕ} {low high centerLow centerHigh : ℤ}
    (hn : 0 ≤ (n : ℝ))
    (qualityBounds : (low : ℝ) ≤ scaledQuality ∧ scaledQuality ≤ high)
    (centerBounds : (centerLow : ℝ) ≤ center ∧ center ≤ centerHigh)
    (test : scale ≤ n * ((max (centerLow - (g : ℤ)^2 * high)
      ((g : ℤ)^2 * low - centerHigh) : ℤ) : ℝ)) :
    scale ≤ n * |(g : ℝ)^2 * scaledQuality - center| := by
  have hg := sq_nonneg (g : ℝ)
  have hleft := mul_le_mul_of_nonneg_left qualityBounds.2 hg
  have hright := mul_le_mul_of_nonneg_left qualityBounds.1 hg
  have hl : ((centerLow - (g : ℤ)^2 * high : ℤ) : ℝ) ≤
      |(g : ℝ)^2 * scaledQuality - center| := by
    push_cast
    linarith only [hleft, centerBounds.1, neg_le_abs ((g : ℝ)^2 * scaledQuality - center)]
  have hr : (((g : ℤ)^2 * low - centerHigh : ℤ) : ℝ) ≤
      |(g : ℝ)^2 * scaledQuality - center| := by
    push_cast
    linarith only [hright, centerBounds.2, le_abs_self ((g : ℝ)^2 * scaledQuality - center)]
  have hmax : ((max (centerLow - (g : ℤ)^2 * high)
      ((g : ℤ)^2 * low - centerHigh) : ℤ) : ℝ) ≤
      |(g : ℝ)^2 * scaledQuality - center| := by
    rcases le_total (centerLow - (g : ℤ)^2 * high) ((g : ℤ)^2 * low - centerHigh) with h | h
    · simpa [max_eq_right h] using hr
    · simpa [max_eq_left h] using hl
  exact test.trans (mul_le_mul_of_nonneg_left hmax hn)

#print axioms drift_forces_convergent
#print axioms multiplier_bounds
#print axioms reject_of_signed_gaps

end PrefixSums.MultiplierCertificate
