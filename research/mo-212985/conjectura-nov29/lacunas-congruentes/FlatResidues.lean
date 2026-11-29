import Mathlib

namespace OMA.S_mo_212985.FlatResidues

private def tri (t : ℕ) := t * (t + 1) / 2

private theorem twice_tri (t : ℕ) : 2 * tri t = t * (t + 1) := by
  have hd : 2 ∣ t * (t + 1) := by
    rcases Nat.even_or_odd t with he | ho
    · exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp he) _
    · exact dvd_mul_of_dvd_right (by obtain ⟨k, hk⟩ := ho; omega) _
  exact Nat.mul_div_cancel' hd

/-- On an entire level for which the index offset is a multiple of twice
the lower modulus, the two triangular masses have equal residues. -/
theorem flat_lower (t M k : ℕ) :
    tri (t + 2*M*k) = tri t + M * (k * (2*t + 2*M*k + 1)) := by
  have hu := twice_tri (t + 2*M*k)
  have ht := twice_tri t
  nlinarith only [hu, ht]

/-- The even triangular values realize all residues at every power of two. -/
theorem even_triangular_surjective (a : ℕ) :
    Function.Surjective (fun u : ZMod (2^a) => u * (2*u+1)) := by
  apply Finite.surjective_of_injective
  intro x y eq
  have odd : Odd (2*(x.val+y.val)+1) := ⟨x.val+y.val, by omega⟩
  have natural := (Nat.coprime_two_right.mpr odd).pow_right a
  have unit : IsUnit (2*(x+y)+1) := by
    have h := (ZMod.isUnit_iff_coprime _ _).mpr natural
    simpa using h
  apply unit.mul_right_cancel
  change x*(2*x+1) = y*(2*y+1) at eq
  linear_combination eq

theorem even_tri_formula (u : ℕ) : tri (2*u) = u*(2*u+1) := by
  nlinarith only [twice_tri (2*u)]

/-- Consecutive upper sums with a nonzero difference modulo three cannot
both miss the triangular values translated by the same residue. -/
theorem adjacent_mod_three (v s j : ZMod 3) (hj : j ≠ 0) :
    v-s = 0 ∨ v-s = 1 ∨ v+j-s = 0 ∨ v+j-s = 1 := by
  revert hj
  revert v s j
  decide

#print axioms flat_lower
#print axioms even_triangular_surjective
#print axioms even_tri_formula
#print axioms adjacent_mod_three

end OMA.S_mo_212985.FlatResidues
