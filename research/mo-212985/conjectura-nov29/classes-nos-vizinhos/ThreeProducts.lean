import Mathlib.Tactic

namespace OMA.S_mo_212985.ThreeProducts

theorem integer_square_test (U S v : ℤ) :
    v^2=(8*S+1)*(8*(S+U)+1) ↔
      (8*S+4*U+1-v)*(8*S+4*U+1+v)=16*U^2 := by
  constructor <;> intro h <;> linear_combination -h

/-- The two factors at a displacement from a genuine pair of triangular sums. -/
theorem level_factors (x y z l : ℝ)
    (hl : l^2=(x^2+8*z)*(y^2+8*z)) :
    ((x^2+y^2+16*z-2*l)/4)*((x^2+y^2+16*z+2*l)/4) =
      ((x^2-y^2)/4)^2 := by
  linear_combination -hl / 4

theorem two_prime_steps (r s D e p q : ℝ)
    (hleft : (r+s)*(D-8*p-e)=r*D)
    (hright : (r-s)*(D+8*q+e)=r*D) :
    s^2*D=4*(q-p)*(r^2-s^2) := by
  linear_combination -(r-s)/2*hleft - (r+s)/2*hright

theorem outside_levels (r s D e p q : ℝ) (hl : r+s ≠ 0) (hr : r-s ≠ 0)
    (hleft : (r+s)*(D-8*p-e)=r*D)
    (hright : (r-s)*(D+8*q+e)=r*D) :
    s^2*(D-8*p-e)=4*(q-p)*r*(r-s) ∧
    s^2*(D+8*q+e)=4*(q-p)*r*(r+s) := by
  have h := two_prime_steps r s D e p q hleft hright
  constructor
  · apply mul_left_cancel₀ hl
    linear_combination s^2*hleft + r*h
  · apply mul_left_cancel₀ hr
    linear_combination s^2*hright + r*h

theorem recover_prime (r s D e p q : ℝ) (hs : s ≠ 0)
    (hleft : (r+s)*(D-8*p-e)=r*D)
    (hright : (r-s)*(D+8*q+e)=r*D) :
    p=(q-p)*(r-s)/(2*s)-e/8 := by
  field_simp
  linear_combination -hleft - hright

end OMA.S_mo_212985.ThreeProducts
