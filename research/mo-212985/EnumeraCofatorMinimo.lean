import Mathlib.Algebra.IsPrimePow
import Mathlib.Data.List.Basic
import Lean.Elab.Tactic.Omega

namespace OMA.S_mo_212985.TerminalBound

private def geometry (h J D : ℕ) : Prop :=
  32*h < J ∧ J-h < D ∧ h*D ≤ 148 ∧ (h+J) % 2 = 1

private instance (h J D : ℕ) : Decidable (geometry h J D) :=
  inferInstanceAs (Decidable (32*h < J ∧ J-h < D ∧ h*D ≤ 148 ∧ (h+J) % 2 = 1))

private def rejectsCofactor (Q i : ℕ) : Bool :=
  let y := i+1
  if y ∣ Q then decide (1 < Q/y ∧ ¬ IsPrimePow (Q/y)) else true

private def checkPair (h J D : ℕ) : Bool :=
  if geometry h J D then
    (List.range 37).all (rejectsCofactor (h*J*D*(D+J-h)/4))
  else true

private def checkRow (h J : ℕ) : Bool :=
  (List.range 149).all (checkPair h J)

private def checkHeight (h : ℕ) : Bool :=
  (List.range 149).all (checkRow h)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checkHeight_one : checkHeight 1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checkHeight_two : checkHeight 2 = true := by decide +kernel

/-- At the indicated size, none of the primitive products has prime-power
cofactor at most 37. The relation for `E` also gives opposite parity for
`D,E` from the assumed opposite parity of `h,J`. -/
theorem no_small_primitive_cofactor_37 {h J D E r k y : ℕ}
    (hh : 0 < h) (hJ : 32*h < J) (hD : J-h < D) (hprod : h*D ≤ 148)
    (hE : E = D+J-h) (hpar : (h+J) % 2 = 1)
    (hr : r.Prime) (hy : 0 < y) (hy37 : y ≤ 37)
    (hQ : h*J*D*E/4 = r^k*y) : False := by
  have hsmall : h ≤ 2 := by
    by_contra hlarge
    have three : 3 ≤ h := by omega
    have ninetyFour : 94 ≤ D := by omega
    have impossible := (Nat.mul_le_mul three ninetyFour).trans hprod
    omega
  have dsmall : D ≤ 148 := by
    have bound : D ≤ h*D := by
      simpa using Nat.mul_le_mul_right D hh
    exact bound.trans hprod
  have jsmall : J ≤ 148 := by
    rcases (show h = 1 ∨ h = 2 by omega) with rfl | rfl <;> omega
  have certified : checkHeight h = true := by
    rcases (show h = 1 ∨ h = 2 by omega) with rfl | rfl
    · exact checkHeight_one
    · exact checkHeight_two
  have row : checkRow h J = true :=
    List.all_eq_true.mp certified J (List.mem_range.mpr (by omega))
  have pair : checkPair h J D = true :=
    List.all_eq_true.mp row D (List.mem_range.mpr (by omega))
  have hgeom : geometry h J D := ⟨hJ,hD,hprod,hpar⟩
  rw [checkPair, if_pos hgeom] at pair
  have remainder : rejectsCofactor (h*J*D*E/4) (y-1) = true := by
    rw [hE]
    exact List.all_eq_true.mp pair (y-1) (List.mem_range.mpr (by omega))
  have quotient : h*J*D*E/4/y = r^k := by
    rw [hQ, Nat.mul_div_cancel _ hy]
  have divisor : y ∣ h*J*D*E/4 := by
    rw [hQ, Nat.mul_comm]
    exact dvd_mul_right _ _
  rw [rejectsCofactor, Nat.sub_add_cancel hy, if_pos divisor, quotient] at remainder
  have excluded := of_decide_eq_true remainder
  by_cases hk : k = 0
  · simp [hk] at excluded
  · exact excluded.2 ((isPrimePow_nat_iff _).2 ⟨r,k,hr,Nat.pos_of_ne_zero hk,rfl⟩)

/-- The bound with the original cutoff. -/
theorem no_small_primitive_cofactor {h J D E r k y : ℕ}
    (hh : 0 < h) (hJ : 32*h < J) (hD : J-h < D) (hprod : h*D ≤ 136)
    (hE : E = D+J-h) (hpar : (h+J) % 2 = 1)
    (hr : r.Prime) (hy : 0 < y) (hy34 : y ≤ 34)
    (hQ : h*J*D*E/4 = r^k*y) : False :=
  no_small_primitive_cofactor_37 hh hJ hD (by omega) hE hpar hr hy (by omega) hQ

end OMA.S_mo_212985.TerminalBound

#print axioms OMA.S_mo_212985.TerminalBound.no_small_primitive_cofactor_37

#print axioms OMA.S_mo_212985.TerminalBound.no_small_primitive_cofactor
