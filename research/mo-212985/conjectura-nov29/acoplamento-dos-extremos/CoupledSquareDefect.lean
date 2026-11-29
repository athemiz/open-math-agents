import Mathlib.Tactic.Ring

namespace CoupledSquareDefect

def center (B t : ℤ) : ℤ := (2 * B + 1) * t + B

theorem product_defect (B t V Y : ℤ)
    (hV : 2 * V = B * (B + 1)) (hY : 2 * Y = t * (t + 1)) :
    center B t ^ 2 - 16 * V * Y = (B - t) ^ 2 := by
  calc
    center B t ^ 2 - 16 * V * Y = center B t ^ 2 - 4 * (2 * V) * (2 * Y) := by ring
    _ = (B - t) ^ 2 := by rw [hV, hY]; unfold center; ring

theorem additive_defect (B t V Y : ℤ)
    (hV : 2 * V = B * (B + 1)) (hY : 2 * Y = t * (t + 1)) :
    2 * (V + Y) - center B t = (B - t) ^ 2 := by
  calc
    2 * (V + Y) - center B t = 2 * V + 2 * Y - center B t := by ring
    _ = (B - t) ^ 2 := by rw [hV, hY]; unfold center; ring

theorem overshoot_defect (B t V Y e : ℤ)
    (hV : 2 * V = B * (B + 1)) (hY : 2 * Y = t * (t + 1)) :
    16 * V * (Y + e) - (center B t + 2 * e) ^ 2 =
      -(B - t) ^ 2 + 4 * (B - t) * (2 * B + 1) * e - 4 * e ^ 2 := by
  have hcenter : 4 * V - center B t = (B - t) * (2 * B + 1) := by
    calc
      4 * V - center B t = 2 * (2 * V) - center B t := by ring
      _ = (B - t) * (2 * B + 1) := by rw [hV]; unfold center; ring
  calc
    16 * V * (Y + e) - (center B t + 2 * e) ^ 2 =
        -(center B t ^ 2 - 16 * V * Y) + 4 * (4 * V - center B t) * e - 4 * e ^ 2 := by ring
    _ = -(B - t) ^ 2 + 4 * (B - t) * (2 * B + 1) * e - 4 * e ^ 2 := by
      rw [product_defect B t V Y hV hY, hcenter]
      ring

#print axioms product_defect
#print axioms additive_defect
#print axioms overshoot_defect

end CoupledSquareDefect
