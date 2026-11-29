import DiscriminantSupport
import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib

namespace OMA.S_mo_212985.DiscriminantSupport

/-- The integral model of the quartic quotient, with roots 0, -A and -D. -/
def splitModel (A D : ℤ) : WeierstrassCurve ℤ := ⟨0, A + D, 0, A * D, 0⟩

def offsetModel (a d f : ℤ) : WeierstrassCurve ℤ :=
  splitModel (a * (f - d)) (d * (f - a))

def weight (n : ℤ) : ℤ := 4 * n * (n + 1)

def cutModel (p t b : ℕ) : WeierstrassCurve ℤ :=
  offsetModel (weight t) (weight b) (weight p)

private theorem split_discriminant (A D : ℤ) :
    (splitModel A D).Δ = 16 * (A * D * (D - A)) ^ 2 := by
  simp only [splitModel, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

private theorem split_c4 (A D : ℤ) :
    (splitModel A D).c₄ = 16 * (A ^ 2 - A * D + D ^ 2) := by
  simp only [splitModel, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  ring

theorem discriminant_offsets (a d f : ℤ) :
    (offsetModel a d f).Δ = 16 * (a * d * f * (d - a) * (f - a) * (f - d)) ^ 2 := by
  rw [offsetModel, split_discriminant]
  ring

private theorem weight_sub (x y : ℤ) :
    weight x - weight y = 4 * (x - y) * (x + y + 1) := by
  unfold weight
  ring

/-- This is Mathlib's Weierstrass discriminant, including the power of two. -/
theorem cut_discriminant (p t b : ℕ) (ht : t ≤ b) (hb : b ≤ p) :
    (cutModel p t b).Δ = 2 ^ 26 * (supportProduct p t b : ℤ) ^ 2 := by
  rw [cutModel, discriminant_offsets, weight_sub, weight_sub, weight_sub]
  simp only [supportProduct, weight, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    Nat.cast_ofNat, Nat.cast_sub ht, Nat.cast_sub hb, Nat.cast_sub (ht.trans hb)]
  ring

theorem support_pos {p t b : ℕ} (ht : 0 < t) (htb : t < b) (hbp : b < p) :
    0 < supportProduct p t b := by
  have h₁ : 0 < b - t := Nat.sub_pos_of_lt htb
  have h₂ : 0 < p - t := Nat.sub_pos_of_lt (htb.trans hbp)
  have h₃ : 0 < p - b := Nat.sub_pos_of_lt hbp
  have posB : 0 < b := ht.trans htb
  have posP : 0 < p := posB.trans hbp
  unfold supportProduct
  positivity

theorem terminal_dvd_discriminant {p t b : ℕ} (ht : t ≤ b) (hb : b ≤ p) :
    (p : ℤ) ∣ (cutModel p t b).Δ := by
  have h : p ∣ supportProduct p t b := by
    use 2 * t * (t + 1) * b * (b + 1) * (p + 1) * (b - t) *
      (b + t + 1) * (p - t) * (p + t + 1) * (p - b) * (p + b + 1)
    unfold supportProduct
    ac_rfl
  have hz : (p : ℤ) ∣ (supportProduct p t b : ℤ) := by exact_mod_cast h
  rw [cut_discriminant p t b ht hb, pow_two]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hz _) _

/-- At the terminal prime the two nonzero roots coincide modulo p and c4 is a unit. -/
theorem terminal_not_dvd_c4 {p t b : ℕ} (hp : p.Prime) (ht : 0 < t)
    (htb : t < b) (scale : 4 * b < p) : ¬ (p : ℤ) ∣ (cutModel p t b).c₄ := by
  let : Fact p.Prime := ⟨hp⟩
  have nz (u : ℕ) (hu : 0 < u) (lt : u < p) : (u : ZMod p) ≠ 0 :=
    fun eq => (Nat.not_dvd_of_pos_of_lt hu lt) ((ZMod.natCast_eq_zero_iff u p).mp eq)
  have four : (4 : ZMod p) ≠ 0 := nz 4 (by decide) (by omega)
  have sixteen : (16 : ZMod p) ≠ 0 := by
    have prod := mul_ne_zero four four
    convert prod using 1
    norm_num
  have wt (u : ℕ) (positive : 0 < u) (bound : u + 1 < p) :
      (weight (u : ℤ) : ZMod p) ≠ 0 := by
    have next := nz (u + 1) (by omega) bound
    push_cast at next
    simp only [weight, Int.cast_mul, Int.cast_ofNat, Int.cast_add, Int.cast_natCast, Int.cast_one]
    exact mul_ne_zero (mul_ne_zero four (nz u positive (by omega))) next
  have zero : (weight (p : ℤ) : ZMod p) = 0 := by simp [weight]
  intro divisible
  have modZero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr divisible
  rw [cutModel, offsetModel, split_c4] at modZero
  push_cast at modZero
  rw [zero] at modZero
  have eq : (16 : ZMod p) * ((weight (t : ℤ) : ZMod p) * (weight (b : ℤ) : ZMod p)) ^ 2 = 0 := by
    linear_combination modZero
  exact (mul_ne_zero sixteen (pow_ne_zero _ (mul_ne_zero (wt t ht (by omega))
    (wt b (by omega) (by omega))))) eq

#print axioms cut_discriminant
#print axioms terminal_dvd_discriminant
#print axioms terminal_not_dvd_c4

end OMA.S_mo_212985.DiscriminantSupport
