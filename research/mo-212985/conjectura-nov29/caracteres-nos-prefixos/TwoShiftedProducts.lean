import Mathlib.Tactic

namespace OMA.S_mo_212985.TwoShiftedProducts

private theorem defect {a e u : ℤ} (ha : 0 < a) (he : 0 < e)
    (hu : 0 ≤ u) (hsq : u ^ 2 = a * (a + 8 * e)) :
    0 < a + 4 * e - u ∧ a + 4 * e - u ≤ 4 * e ∧
      (a + 4 * e - u) * (2 * a + 8 * e - (a + 4 * e - u)) = 16 * e ^ 2 := by
  have lower : a ≤ u := by
    by_contra! h
    have hprod := mul_pos (sub_pos.mpr h) (show 0 < a + u by omega)
    have hdiff := mul_pos ha (show 0 < 8 * e by omega)
    nlinarith only [hprod, hdiff, hsq]
  have upper : u < a + 4 * e := by
    by_contra! h
    have hprod := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ u + (a + 4 * e) by omega)
    nlinarith only [hprod, hsq, mul_pos he he]
  refine ⟨by omega, by omega, ?_⟩
  nlinarith only [hsq]

theorem required_separation {a b e u v : ℤ}
    (ha : 0 < a) (hab : a < b) (he : 0 < e)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hsq : u ^ 2 = a * (a + 8 * e)) (htq : v ^ 2 = b * (b + 8 * e)) :
    a * b ≤ 8 * e ^ 2 * (b - a) := by
  let c := a + 4 * e - u
  let d := b + 4 * e - v
  obtain ⟨hc, hcmax, hcprod⟩ := defect ha he hu hsq
  obtain ⟨hd, hdmax, hdprod⟩ := defect (ha.trans hab) he hv htq
  change 0 < c at hc
  change c ≤ 4 * e at hcmax
  change c * (2 * a + 8 * e - c) = 16 * e ^ 2 at hcprod
  change 0 < d at hd
  change d ≤ 4 * e at hdmax
  change d * (2 * b + 8 * e - d) = 16 * e ^ 2 at hdprod
  let z := 2 * a + 8 * e - c - d
  have hz : 2 * a ≤ z := by dsimp [z]; omega
  have hz0 : 0 ≤ z := by omega
  have step : (c - d) * z = 2 * d * (b - a) := by
    dsimp [z]
    linear_combination hcprod - hdprod
  have ordered : d < c := by
    by_contra! h
    have weak := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hz0
    have strong := mul_pos (show 0 < 2 * d by omega) (sub_pos.mpr hab)
    linarith only [step, weak, strong]
  have separated : a ≤ d * (b - a) := by
    have scale := mul_le_mul_of_nonneg_right (show 1 ≤ c - d by omega) hz0
    nlinarith only [scale, step, hz]
  have upper : b * d ≤ 8 * e ^ 2 := by
    have scale := mul_le_mul_of_nonneg_left
      (show 2 * b ≤ 2 * b + 8 * e - d by omega) (le_of_lt hd)
    nlinarith only [scale, hdprod]
  calc
    a * b ≤ (d * (b - a)) * b :=
      mul_le_mul_of_nonneg_right separated (le_of_lt (ha.trans hab))
    _ = (b * d) * (b - a) := by ring
    _ ≤ 8 * e ^ 2 * (b - a) :=
      mul_le_mul_of_nonneg_right upper (le_of_lt (sub_pos.mpr hab))

end OMA.S_mo_212985.TwoShiftedProducts

#print axioms OMA.S_mo_212985.TwoShiftedProducts.required_separation
