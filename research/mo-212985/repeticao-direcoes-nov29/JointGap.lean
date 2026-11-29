import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

namespace JointGap

def defect (q h z u : ℤ) : ℤ := q ^ 2 * u - h * z ^ 2

private theorem defect_cast (q h z u : ℤ) (hq : q ≠ 0) (hh : h ≠ 0) :
    (defect q h z u : ℚ) = (h : ℚ) * (q : ℚ) ^ 2 *
      ((u : ℚ) / (h : ℚ) - ((z : ℚ) / (q : ℚ)) ^ 2) := by
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  have hh' : (h : ℚ) ≠ 0 := by exact_mod_cast hh
  push_cast [defect]
  field_simp [hq', hh']

/-- The lower and upper centers give the two rational forms of the defects. -/
theorem two_residues (x v z q h : ℤ) (hq : q ≠ 0) (hh : h ≠ 0)
    (hv : 2 * v = 2 * x + h) :
    (defect q h z x : ℚ) = (h : ℚ) * (q : ℚ) ^ 2 *
      ((x : ℚ) / (h : ℚ) - ((z : ℚ) / (q : ℚ)) ^ 2) ∧
    (defect q h z v : ℚ) = (h : ℚ) * (q : ℚ) ^ 2 *
      ((x : ℚ) / (h : ℚ) + 1 / 2 - ((z : ℚ) / (q : ℚ)) ^ 2) := by
  refine ⟨defect_cast q h z x hq hh, ?_⟩
  have hv' : 2 * (v : ℚ) = 2 * (x : ℚ) + (h : ℚ) := by exact_mod_cast hv
  have hh' : (h : ℚ) ≠ 0 := by exact_mod_cast hh
  have hd : (v : ℚ) / (h : ℚ) = (x : ℚ) / (h : ℚ) + 1 / 2 := by
    field_simp [hh']
    linarith only [hv']
  rw [defect_cast q h z v hq hh, hd]

/-- The product of the defects is congruent to `q^4 * x * v` modulo `z`. -/
theorem gcd_dvd_defect_product (x v z q h : ℤ) :
    (Int.gcd (x * v) z : ℤ) ∣ defect q h z x * defect q h z v := by
  have hx : (Int.gcd (x * v) z : ℤ) ∣ x * v := Int.gcd_dvd_left _ _
  have hz : (Int.gcd (x * v) z : ℤ) ∣ z := Int.gcd_dvd_right _ _
  have hz₂ : (Int.gcd (x * v) z : ℤ) ∣ z ^ 2 := by
    rw [pow_two]
    exact dvd_mul_of_dvd_left hz z
  rw [show defect q h z x * defect q h z v =
    q ^ 4 * (x * v) + z ^ 2 * (h ^ 2 * z ^ 2 - h * q ^ 2 * (x + v)) by
      unfold defect
      ring]
  exact dvd_add (dvd_mul_of_dvd_right hx _) (dvd_mul_of_dvd_left hz₂ _)

theorem gcd_le_abs_defect_product (x v z q h : ℤ)
    (hx : defect q h z x ≠ 0) (hv : defect q h z v ≠ 0) :
    Int.gcd (x * v) z ≤ (defect q h z x).natAbs * (defect q h z v).natAbs := by
  rw [← Int.natAbs_mul]
  apply Nat.le_of_dvd (Int.natAbs_pos.mpr (mul_ne_zero hx hv))
  simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr
    (gcd_dvd_defect_product x v z q h)

theorem centered_lcm_dvd {x v q z db dp : ℕ}
    (hscale : x * db = q * dp) (hv : v ∣ db) (hz : 4 * z ∣ dp) :
    Nat.lcm (x * v) (4 * q * z) ∣ x * db := by
  apply Nat.lcm_dvd (Nat.mul_dvd_mul_left x hv)
  rw [hscale, show 4 * q * z = q * (4 * z) by ring]
  exact Nat.mul_dvd_mul_left q hz

/-- The centered gap bound with the positive gcd cleared from its denominator. -/
theorem centered_gap_times_gcd {x v q z db dp : ℕ}
    (hx : 0 < x) (hq : 0 < q) (hz₀ : 0 < z) (hdb : 0 < db)
    (hodd : Odd (x * v)) (hscale : x * db = q * dp) (hv : v ∣ db) (hz : 4 * z ∣ dp) :
    4 * v ^ 2 * z ≤ (v * db) * Nat.gcd (x * v) z := by
  have hlcm := Nat.le_of_dvd (Nat.mul_pos hx hdb) (centered_lcm_dvd hscale hv hz)
  have hcop : Nat.Coprime 4 (x * v) := by
    simpa only [show 2 ^ 2 = (4 : ℕ) by decide] using hodd.coprime_two_left.pow_left 2
  have hcancel : Nat.gcd (x * v) (4 * q * z) = Nat.gcd (x * v) (q * z) := by
    rw [show 4 * q * z = 4 * (q * z) by ring, hcop.gcd_mul_left_cancel_right]
  have hg : Nat.gcd (x * v) (4 * q * z) ≤ q * Nat.gcd (x * v) z := by
    rw [hcancel]
    apply Nat.le_of_dvd (Nat.mul_pos hq (Nat.gcd_pos_of_pos_right _ hz₀))
    exact (Nat.gcd_mul_right_dvd_mul_gcd (x * v) q z).trans
      (Nat.mul_dvd_mul_right (Nat.gcd_dvd_right (x * v) q) _)
  have h₁ : 4 * v * q * z ≤ db * Nat.gcd (x * v) (4 * q * z) := by
    apply Nat.le_of_mul_le_mul_left _ hx
    calc
      x * (4 * v * q * z) = (x * v) * (4 * q * z) := by ring
      _ = Nat.gcd (x * v) (4 * q * z) * Nat.lcm (x * v) (4 * q * z) :=
        (Nat.gcd_mul_lcm _ _).symm
      _ ≤ Nat.gcd (x * v) (4 * q * z) * (x * db) := Nat.mul_le_mul_left _ hlcm
      _ = x * (db * Nat.gcd (x * v) (4 * q * z)) := by ring
  apply Nat.le_of_mul_le_mul_left _ hq
  calc
    q * (4 * v ^ 2 * z) = v * (4 * v * q * z) := by ring
    _ ≤ v * (db * Nat.gcd (x * v) (4 * q * z)) := Nat.mul_le_mul_left _ h₁
    _ = (v * db) * Nat.gcd (x * v) (4 * q * z) := by ring
    _ ≤ (v * db) * (q * Nat.gcd (x * v) z) := Nat.mul_le_mul_left _ hg
    _ = q * ((v * db) * Nat.gcd (x * v) z) := by ring

#print axioms two_residues
#print axioms gcd_dvd_defect_product
#print axioms gcd_le_abs_defect_product
#print axioms centered_lcm_dvd
#print axioms centered_gap_times_gcd

end JointGap
