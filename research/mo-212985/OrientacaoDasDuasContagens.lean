import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

namespace OMA.S_mo_212985.RankOrientation

/-- The two triangle-coordinate chord errors have opposite geometric
orientations. Their weighted sum is the count determinant times the
total increase in the common triangular coordinate. -/
theorem rank_determinant_balance {x z u v t₀ t₁ t₂ lower upper : ℝ}
    (hLower : lower = (x + z) * (t₁ - t₀) - x * (t₂ - t₀))
    (hUpper : upper = u * (t₂ - t₀) - (u + v) * (t₁ - t₀)) :
    (u * z - v * x) * (t₂ - t₀) = (u + v) * lower + (x + z) * upper := by
  rw [hLower, hUpper]
  ring

theorem rank_secants_strict {x z u v t₀ t₁ t₂ lower upper : ℝ}
    (hLower : lower = (x + z) * (t₁ - t₀) - x * (t₂ - t₀))
    (hUpper : upper = u * (t₂ - t₀) - (u + v) * (t₁ - t₀))
    (jPos : 0 < x + z) (kPos : 0 < u + v) (rise : t₀ < t₂)
    (lPos : 0 < lower) (uNonneg : 0 ≤ upper) : v * x < u * z := by
  have pos : 0 < (u * z - v * x) * (t₂ - t₀) := by
    rw [rank_determinant_balance hLower hUpper]
    exact add_pos_of_pos_of_nonneg (mul_pos kPos lPos) (mul_nonneg jPos.le uNonneg)
  exact sub_pos.mp (pos_of_mul_pos_left pos (sub_pos.mpr rise).le)

/-- Numerators of the two outer chord tests for four ordered rank pairs.
The middle portion may have zero length. -/
theorem disjoint_rank_secants {x y z u v w headDet tailDet : ℝ}
    (headDef : headDet = u * (y + z) - x * (v + w))
    (tailDef : tailDet = (u + v) * z - (x + y) * w)
    (first : 0 < x) (last : 0 < z) (width : 0 < x + y + z)
    (headPos : 0 < headDet) (tailPos : 0 < tailDet) : w * x < u * z := by
  have eq : (u * z - w * x) * (x + y + z) = z * headDet + x * tailDet := by
    rw [headDef, tailDef]
    ring
  have pos : 0 < (u * z - w * x) * (x + y + z) := by
    rw [eq]
    exact add_pos (mul_pos last headPos) (mul_pos first tailPos)
  exact sub_pos.mp (pos_of_mul_pos_left pos width.le)

#print axioms rank_determinant_balance
#print axioms rank_secants_strict
#print axioms disjoint_rank_secants

end OMA.S_mo_212985.RankOrientation
