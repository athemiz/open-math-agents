import Mathlib.Tactic

namespace OMA.S_mo_212985.GapArea

/-- Subtracting the prime-gap area from the triangular mass isolates the overshoot. -/
theorem twice_area_excess {B t h T_B Y p i W : ℤ}
    (hB : 2 * T_B = B * (B + 1)) (ht : 2 * Y = t * (t + 1)) (hh : h = B - t) :
    2 * (T_B - (p * i - W) - t - (B * t - p * i)) =
      h * (h + 1) + 2 * (W - Y) := by
  subst h
  linear_combination hB + ht

theorem deficit_vs_slack {T_B Y U p i W : ℤ} (hU : U = T_B - Y) :
    (U - (p * i - 2 * W)) - (T_B - (p * i - W)) = W - Y := by
  linear_combination hU

theorem denominator_gt_forty {a d : ℤ} (hd : 0 < d)
    (hnear : 39 * d < 40 * a) (hstrict : a < d) : 41 ≤ d := by
  omega

theorem lower_mass_square_root {m n : ℤ} (hn : 0 < n) (hnm : n < m)
    (hnear : 39 * m ^ 2 < 40 * n ^ 2) : 80 ≤ m := by
  by_contra! hm
  have hmpos : 0 < m := lt_trans hn hnm
  have hratio : 79 * n ≤ 78 * m := by omega
  have hsq : (79 * n) ^ 2 ≤ (78 * m) ^ 2 := by
    gcongr
  have hpos : 0 < m ^ 2 := by positivity
  nlinarith only [hsq, hnear, hpos]

theorem triangular_mass_square_root {m n : ℤ} (hn : 0 < n) (hnm : n < m)
    (hnear : 6171 * m ^ 2 < 6176 * n ^ 2) : 2470 ≤ m := by
  by_contra! hm
  have hmpos : 0 < m := lt_trans hn hnm
  have hratio : 2469 * n ≤ 2468 * m := by omega
  have hsq : (2469 * n) ^ 2 ≤ (2468 * m) ^ 2 := by
    gcongr
  have hpos : 0 < m ^ 2 := by positivity
  nlinarith only [hsq, hnear, hpos]

#print axioms twice_area_excess
#print axioms deficit_vs_slack
#print axioms denominator_gt_forty
#print axioms lower_mass_square_root
#print axioms triangular_mass_square_root

end OMA.S_mo_212985.GapArea
