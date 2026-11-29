import Mathlib.Tactic

namespace OMA.S_mo_212985.PrimitiveCenters

/-- Twice a triangular difference is the product of the two endpoint factors. -/
private theorem centered_difference (a b : ℤ) :
    (2 * a + 1) ^ 2 - (2 * b + 1) ^ 2 = 4 * (a * (a + 1) - b * (b + 1)) := by
  ring

/-- The same common scale cancels from both centered prime shares. -/
theorem centered_masses {p B t U V Y G d c s : ℤ}
    (ht : 2 * Y = t * (t + 1))
    (hB : 2 * (U + Y) = B * (B + 1))
    (hp : 2 * (V + Y) = p * (p + 1))
    (hd : 2 * t + 1 = G * d) (hc : 2 * B + 1 = G * c)
    (hs : 2 * p + 1 = G * s) :
    8 * U = G ^ 2 * (c ^ 2 - d ^ 2) ∧
    8 * Y + 1 = G ^ 2 * d ^ 2 ∧
    8 * V = G ^ 2 * (s ^ 2 - d ^ 2) := by
  have lo := centered_difference B t
  have hi := centered_difference p t
  rw [hc, hd] at lo
  rw [hs, hd] at hi
  constructor
  · linear_combination 4 * hB - 4 * ht - lo
  constructor
  · linear_combination 4 * ht + (2 * t + 1 + G * d) * hd
  · linear_combination 4 * hp - 4 * ht - hi

/-- On a primitive direction the lower prime mass is quadratic in the scale. -/
theorem lower_at_scale {U G c d h : ℤ}
    (mass : 8 * U = G ^ 2 * (c ^ 2 - d ^ 2)) (center : c = d + 2 * h) :
    2 * U = h * (d + h) * G ^ 2 := by
  rw [center] at mass
  linarith only [show 8 * U = 4 * (h * (d + h) * G ^ 2) by
    calc 8 * U = _ := mass
         _ = _ := by ring]

end OMA.S_mo_212985.PrimitiveCenters
