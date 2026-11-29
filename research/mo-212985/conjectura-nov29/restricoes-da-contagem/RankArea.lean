import Mathlib.Tactic

namespace OMA.S_mo_212985.RankArea

/-- The exact weighted area identity at any upper rank, after the signed-sum correction. -/
theorem weighted_norm {u n k r V Y U W E x z : ℤ}
    (hV : 8 * V + 1 = z ^ 2) (hY : 8 * Y + 1 = x ^ 2)
    (hU : U = V - Y) (hW : W = Y + E) :
    (n - k) * (8 * (u * V - (n * r - W)) + u + 1)
      + n * (8 * ((n - k) * r - (W - U)) - 1)
    = ((u + 1) * n - u * k) * z ^ 2 - (n + k) * x ^ 2 - 8 * k * E := by
  rw [hU, hW]
  linear_combination ((u + 1) * n - u * k) * hV - (n + k) * hY

theorem linear_in_rank {u n k x z E : ℤ} :
    ((u + 1) * n - u * k) * z ^ 2 - (n + k) * x ^ 2 - 8 * k * E =
    n * ((u + 1) * z ^ 2 - x ^ 2) - k * (u * z ^ 2 + x ^ 2 + 8 * E) := by
  ring

/-- Numerator after substituting the rank class where the observed norm vanishes. -/
theorem numerator_product {u x z E : ℤ}
    (R C : ℤ) (hR : R = u * z ^ 2 + x ^ 2 + 8 * E)
    (hC : C = (u + 1) * z ^ 2 - x ^ 2) :
    ((u + 1) * R - u * C) * (R + C) =
    ((2 * u + 1) * x ^ 2 + 8 * (u + 1) * E) * ((2 * u + 1) * z ^ 2 + 8 * E) := by
  rw [hR, hC]
  ring

theorem determinant_of_factors {x z E : ℤ} :
    (2 * x ^ 2 + 8 * E) * (z ^ 2 + 8 * E) - 2 * z ^ 2 * (x ^ 2 + 8 * E) =
    8 * E * (2 * x ^ 2 - z ^ 2 + 8 * E) := by
  ring

#print axioms weighted_norm
#print axioms linear_in_rank
#print axioms numerator_product
#print axioms determinant_of_factors

end OMA.S_mo_212985.RankArea
