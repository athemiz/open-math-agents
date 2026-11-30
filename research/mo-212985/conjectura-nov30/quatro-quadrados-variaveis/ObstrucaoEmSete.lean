import Mathlib

namespace MO212985.TwoPrimeClasses

/-- If 7 divides the middle form at a primitive pair, the first form is a nonsquare modulo 7. -/
theorem first_nonsquare_at_seven :
    ∀ a b z : ZMod 7, b ≠ 0 → a ^ 2 = 2 * b ^ 2 → 2 * a ^ 2 ≠ b ^ 2 + z ^ 2 := by
  decide

/-- If 7 divides the first form, the middle form cannot be a square either. -/
theorem middle_nonsquare_at_seven :
    ∀ a b z : ZMod 7, a ≠ 0 → b ^ 2 = 2 * a ^ 2 → 2 * b ^ 2 ≠ a ^ 2 + z ^ 2 := by
  intro a b z
  exact first_nonsquare_at_seven b a z

/-- This applies at integer centers, with either ordering of the two forms. -/
theorem integer_seven_obstruction (a b z : ℤ) (hb : (b : ZMod 7) ≠ 0)
    (hseven : (a : ZMod 7) ^ 2 = 2 * (b : ZMod 7) ^ 2) :
    2 * a ^ 2 - b ^ 2 ≠ z ^ 2 := by
  intro eq
  have hz : 2 * a ^ 2 = b ^ 2 + z ^ 2 := by linarith
  have cast_eq := congrArg (fun n : ℤ => (n : ZMod 7)) hz
  push_cast at cast_eq
  exact first_nonsquare_at_seven a b z hb hseven cast_eq

#print axioms integer_seven_obstruction

end MO212985.TwoPrimeClasses
