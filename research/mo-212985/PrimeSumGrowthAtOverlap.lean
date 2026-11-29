import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace OMA.S_mo_212985.PrimeSumGrowth

/-- The main term of the weighted prime sum. -/
noncomputable def lower (x : ℝ) : ℝ := x ^ 2 / (2 * Real.log x)

/-- A simple upper envelope implied by Axler's Theorem 1.1 for `log x ≥ 19`. -/
noncomputable def upper (x : ℝ) : ℝ := lower x * (1 + 1 / Real.log x)

private theorem log_add_le {p h : ℝ} (hp : 0 < p) (hh : 0 ≤ h) :
    Real.log (p + h) ≤ Real.log p + h / p := by
  have hp0 : p ≠ 0 := hp.ne'
  have hu : 0 ≤ h / p := div_nonneg hh hp.le
  have hpositive : 0 < 1 + h / p := by linarith
  have hfactor : p * (1 + h / p) = p + h := by
    field_simp
  calc
    Real.log (p + h) = Real.log p + Real.log (1 + h / p) := by
      rw [← hfactor, Real.log_mul hp0 hpositive.ne']
    _ ≤ Real.log p + h / p := by
      have bound := Real.log_le_sub_one_of_pos hpositive
      linarith only [bound]

private theorem rational_increment {p h w : ℝ} (hp : 0 < p) (hh : 0 ≤ h) (hw : 5 ≤ w) :
    (9 / 10 : ℝ) * (p * h / w) ≤
      (p + h) ^ 2 / (2 * (w + h / p)) - p ^ 2 / (2 * w) := by
  have hp0 : p ≠ 0 := hp.ne'
  have hwpos : 0 < w := by linarith
  have hwp : 0 < w + h / p := add_pos_of_pos_of_nonneg hwpos (div_nonneg hh hp.le)
  have hw0 : w ≠ 0 := hwpos.ne'
  have hwp0 : w + h / p ≠ 0 := hwp.ne'
  have identity :
      (p + h) ^ 2 / (2 * (w + h / p)) - p ^ 2 / (2 * w) - (9 / 10 : ℝ) * (p * h / w) =
        ((w / 5 - 1) * p * h + (w - 9 / 5) * h ^ 2) / (2 * w * (w + h / p)) := by
    field_simp
    ring
  have hfirst : 0 ≤ w / 5 - 1 := by linarith
  have hsecond : 0 ≤ w - 9 / 5 := by linarith
  apply sub_nonneg.mp
  rw [identity]
  exact div_nonneg (add_nonneg (mul_nonneg (mul_nonneg hfirst hp.le) hh)
    (mul_nonneg hsecond (sq_nonneg h))) (by positivity)

private theorem upper_scaled {B L U : ℝ} (hL : 19 ≤ L)
    (hU : U ≤ B ^ 2 / (2 * L) * (1 + 1 / L)) :
    U ≤ (11 / 20 : ℝ) * (B ^ 2 / L) := by
  have Lpos : 0 < L := by linarith
  have hratio : (1 : ℝ) / L ≤ 1 / 19 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hL
  have scale : 0 ≤ B ^ 2 / L := by positivity
  calc
    U ≤ B ^ 2 / (2 * L) * (1 + 1 / L) := hU
    _ ≤ B ^ 2 / (2 * L) * (1 + 1 / 19) :=
      mul_le_mul_of_nonneg_left (by linarith only [hratio]) (by positivity)
    _ = (10 / 19 : ℝ) * (B ^ 2 / L) := by ring
    _ ≤ (11 / 20 : ℝ) * (B ^ 2 / L) := by linarith only [scale]

private theorem growth_of_bounds {B p h L w U Y W : ℝ}
    (hL : 19 ≤ L) (hB : 100 * L ≤ B) (hp : 4 * B ≤ p) (hh : 3 * B / 4 ≤ h)
    (hwL : L ≤ w) (hwtwo : w ≤ 2 * L)
    (hU : U ≤ B ^ 2 / (2 * L) * (1 + 1 / L))
    (hYLower : p ^ 2 / (2 * w) ≤ Y)
    (hYUpper : Y ≤ p ^ 2 / (2 * w) * (1 + 1 / w))
    (hYTri : Y ≤ B * (B + 1) / 2)
    (hW : (p + h) ^ 2 / (2 * (w + h / p)) ≤ W) : U + B + 1 < W - Y := by
  have Lpos : 0 < L := by linarith
  have Bpos : 0 < B := by linarith
  have ppos : 0 < p := by linarith
  have hnonneg : 0 ≤ h := by linarith
  have wpos : 0 < w := by linarith
  have w0 : w ≠ 0 := wpos.ne'
  have largeProduct : 3 * B ^ 2 ≤ p * h := by
    calc
      3 * B ^ 2 = (4 * B) * (3 * B / 4) := by ring
      _ ≤ p * h := mul_le_mul hp hh (by positivity) ppos.le
  have main : (27 / 20 : ℝ) * (B ^ 2 / L) ≤ (9 / 10 : ℝ) * (p * h / w) := by
    calc
      (27 / 20 : ℝ) * (B ^ 2 / L) = (9 / 10 : ℝ) * ((3 * B ^ 2) / (2 * L)) := by ring
      _ ≤ (9 / 10 : ℝ) * ((p * h) / (2 * L)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right largeProduct (by positivity)) (by norm_num)
      _ ≤ (9 / 10 : ℝ) * ((p * h) / w) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (mul_nonneg ppos.le hnonneg) wpos hwtwo)
          (by norm_num)
  have lowerGrowth : (9 / 10 : ℝ) * (p * h / w) ≤ W - p ^ 2 / (2 * w) :=
    (rational_increment ppos hnonneg (by linarith)).trans (sub_le_sub_right hW _)
  have pSquared : p ^ 2 ≤ B * (B + 1) * w := by
    calc
      p ^ 2 ≤ B * (B + 1) / 2 * (2 * w) :=
        (div_le_iff₀ (by positivity : 0 < 2 * w)).mp (hYLower.trans hYTri)
      _ = B * (B + 1) * w := by ring
  have extra : p ^ 2 / (2 * w ^ 2) ≤ (11 / 20 : ℝ) * (B ^ 2 / L) := by
    have one : B + 1 ≤ (11 / 10 : ℝ) * B := by linarith
    calc
      p ^ 2 / (2 * w ^ 2) ≤ (B * (B + 1) * w) / (2 * w ^ 2) :=
        div_le_div_of_nonneg_right pSquared (by positivity)
      _ = (B * (B + 1)) / (2 * w) := by field_simp
      _ ≤ (B * ((11 / 10 : ℝ) * B)) / (2 * w) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left one Bpos.le) (by positivity)
      _ ≤ (B * ((11 / 10 : ℝ) * B)) / (2 * L) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      _ = (11 / 20 : ℝ) * (B ^ 2 / L) := by ring
  have hY : Y ≤ p ^ 2 / (2 * w) + p ^ 2 / (2 * w ^ 2) := by
    calc
      Y ≤ p ^ 2 / (2 * w) * (1 + 1 / w) := hYUpper
      _ = p ^ 2 / (2 * w) + p ^ 2 / (2 * w ^ 2) := by field_simp
  have enough : (4 / 5 : ℝ) * (B ^ 2 / L) ≤ W - Y :=
    by linarith only [lowerGrowth, main, extra, hY]
  have endpointCost : B + 1 ≤ (1 / 50 : ℝ) * (B ^ 2 / L) := by
    have mulBound := mul_le_mul_of_nonneg_left hB Bpos.le
    have twoB : 2 * B ≤ (1 / 50 : ℝ) * (B ^ 2 / L) := by
      rw [← mul_div_assoc]
      apply (le_div_iff₀ Lpos).mpr
      nlinarith only [mulBound]
    linarith only [twoB, hB, hL]
  have cost : U + B + 1 ≤ (57 / 100 : ℝ) * (B ^ 2 / L) :=
    by linarith only [endpointCost, upper_scaled hL hU]
  have scale : 0 < B ^ 2 / L := by positivity
  exact cost.trans_lt ((show (57 / 100 : ℝ) * (B ^ 2 / L) < (4 / 5 : ℝ) * (B ^ 2 / L)
    by linarith only [scale]).trans_le enough)

/-- At a prime/nonprime overlap of value `Y`, let `h - 1` be the largest index
whose triangular value is at most `Y`. With the stated prime-sum estimates for
`U = P(B)`, `Y = P(p)` and `W = P(p+h)`, the actual increment exceeds `U+B+1`.
The inequalities also apply when `Y` equals that triangular value. -/
theorem prime_sum_growth_at_overlap {B p h U Y W : ℝ}
    (hL : 19 ≤ Real.log B) (hB : 100 * Real.log B ≤ B)
    (hp : 4 * B ≤ p) (hpY : p ≤ Y) (hU0 : 0 ≤ U)
    (hOverlap : Y = B * (B + 1) / 2 - U)
    (hh : 0 ≤ h) (hTriLower : (h - 1) * h / 2 ≤ Y) (hTriUpper : Y < h * (h + 1) / 2)
    (hU : U ≤ upper B) (hYLower : lower p ≤ Y) (hYUpper : Y ≤ upper p)
    (hW : lower (p + h) ≤ W) : U + B + 1 < W - Y ∧ (B + 1) * (B + 2) / 2 < W := by
  have Bpos : 0 < B := by linarith
  have ppos : 0 < p := by linarith
  have hphpos : 0 < p + h := add_pos_of_pos_of_nonneg ppos hh
  have Lpos : 0 < Real.log B := by linarith
  have hYTri : Y ≤ B * (B + 1) / 2 := by linarith only [hOverlap, hU0]
  have hUsimple : U ≤ B ^ 2 / 8 := by
    have scaled := upper_scaled hL (show U ≤ B ^ 2 / (2 * Real.log B) * (1 + 1 / Real.log B) from hU)
    apply scaled.trans
    calc
      (11 / 20 : ℝ) * (B ^ 2 / Real.log B) ≤ (11 / 20 : ℝ) * (B ^ 2 / 19) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hL) (by norm_num)
      _ ≤ B ^ 2 / 8 := by nlinarith only [sq_nonneg B]
  have hwide : 3 * B / 4 ≤ h := by
    by_contra! small
    have mono : (3 * B / 4 - h) * (3 * B / 4 + h + 1) ≥ 0 :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith only [mono, hTriUpper, hOverlap, hUsimple, Bpos, sq_nonneg B]
  have hshort : h ≤ B + 1 := by
    by_contra! large
    have mono : 0 < (h - 1 - B) * (h + B) := mul_pos (by linarith) (by linarith)
    nlinarith only [mono, hTriLower, hYTri]
  have hph : p + h ≤ B ^ 2 := by
    have large : 0 ≤ B * (B - 4) := mul_nonneg Bpos.le (by linarith)
    have four : 4 ≤ B := by linarith
    nlinarith only [large, four, hpY, hYTri, hshort]
  have wL : Real.log B ≤ Real.log p := (Real.log_le_log_iff Bpos ppos).mpr (by linarith)
  have wp : 0 < Real.log (p + h) := by
    have increasing := (Real.log_le_log_iff ppos hphpos).mpr (by linarith : p ≤ p + h)
    linarith only [increasing, wL, Lpos]
  have wtwo : Real.log p ≤ 2 * Real.log B := by
    have bound : p ≤ B ^ 2 := by linarith only [hh, hph]
    have hsq : 0 < B ^ 2 := by positivity
    have inc := (Real.log_le_log_iff ppos hsq).mpr bound
    rwa [Real.log_pow, Nat.cast_ofNat] at inc
  have wLower : (p + h) ^ 2 / (2 * (Real.log p + h / p)) ≤ W := by
    apply le_trans _ hW
    exact div_le_div_of_nonneg_left (sq_nonneg (p + h)) (by positivity)
      (mul_le_mul_of_nonneg_left (log_add_le ppos hh) (by norm_num))
  have growth := growth_of_bounds hL hB hp hwide wL wtwo hU hYLower hYUpper hYTri wLower
  exact ⟨growth, by nlinarith only [growth, hOverlap]⟩

#print axioms prime_sum_growth_at_overlap

end OMA.S_mo_212985.PrimeSumGrowth
