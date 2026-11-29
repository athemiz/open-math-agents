import Mathlib.Tactic

namespace OMA.S_mo_212985.ShiftedMasses

noncomputable def target (y : ℝ) : ℝ := (y ^ 2 - 1) / 8
noncomputable def primeMass (x y : ℝ) : ℝ := (x ^ 2 - y ^ 2) / 8

theorem even_center_det (b t c s : ℤ)
    (h : |(2*c+1)*(2*t+1) - (2*b+1)*(2*s+1)| < 2) :
    (2*c+1)*(2*t+1) = (2*b+1)*(2*s+1) := by
  rw [abs_lt] at h
  have hd : (2*c+1)*(2*t+1) - (2*b+1)*(2*s+1) =
      2*(2*c*t+c+t-2*b*s-b-s) := by ring
  omega

theorem determinant_bound (x y x' y' α E : ℝ)
    (hy : 0 < y) (hy' : 0 < y')
    (h : |x/y-α| ≤ E/y^2) (h' : |x'/y'-α| ≤ E/y'^2) :
    |x'*y-x*y'| ≤ E*(y'/y+y/y') := by
  have heq : x'*y-x*y' = (x'/y'-α)*(y*y') - (x/y-α)*(y*y') := by
    field_simp
    ring
  rw [heq, ← sub_mul, abs_mul, abs_of_pos (mul_pos hy hy')]
  calc
    _ ≤ (|x'/y'-α|+|x/y-α|)*(y*y') := by
      exact mul_le_mul_of_nonneg_right (abs_sub _ _) (by positivity)
    _ ≤ (E/y'^2+E/y^2)*(y*y') := by gcongr
    _ = _ := by field_simp; ring

theorem centered_relation (x y x' y' : ℝ) (h : x'*y=x*y') :
    8*(target y'*primeMass x y-target y*primeMass x' y') =
      primeMass x' y'-primeMass x y := by
  unfold target primeMass
  have hs := congrArg (fun z : ℝ => z^2) h
  linear_combination -hs / 8

theorem exceptional_shift (x y x' y' θ : ℝ) (h : x'*y=x*y')
    (hU : primeMass x' y' ≠ primeMass x y)
    (heq : (target y'+θ)*primeMass x y=(target y+θ)*primeMass x' y') :
    θ = 1/8 := by
  have hr := centered_relation x y x' y' h
  have hp : (8*θ-1)*(primeMass x' y'-primeMass x y)=0 := by
    linear_combination hr - 8*heq
  have := (mul_eq_zero.mp hp).resolve_right (sub_ne_zero.mpr hU)
  linarith

end OMA.S_mo_212985.ShiftedMasses
