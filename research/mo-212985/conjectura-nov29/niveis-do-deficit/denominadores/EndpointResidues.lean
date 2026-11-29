import Mathlib.Tactic

namespace MO212985.EndpointResidues

/-- The new prime q contributes zero modulo q to the successor prefix. -/
theorem adjacent_iff {Y T C p q : ℤ} (shortUpper : |Y - T| < p)
    (nonnegativeLower : 0 ≤ C - T) (shortLower : C - T < q) :
    (p ∣ Y - T) ∧ (q ∣ Y + q - C) ↔ Y = T ∧ C = T := by
  constructor
  · rintro ⟨first, second⟩
    have hy : Y - T = 0 := Int.eq_zero_of_abs_lt_dvd first shortUpper
    have hq : q ∣ q - (Y + q - C) := dvd_sub (dvd_refl q) second
    have lower : q ∣ C - T := by
      convert hq using 1
      omega
    have hc := Int.eq_zero_of_dvd_of_nonneg_of_lt nonnegativeLower shortLower lower
    omega
  · rintro ⟨rfl, rfl⟩
    simp

/-- A nonsquare coefficient combines two residue tests in any field. -/
theorem nonsquare_iff {K : Type*} [Field K] {ν a b : K}
    (nonsquare : ∀ u : K, u ^ 2 ≠ ν) :
    a ^ 2 - ν * b ^ 2 = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro eqn
    by_cases hb : b = 0
    · subst b
      simpa using eqn
    · exfalso
      apply nonsquare (a / b)
      rw [div_pow]
      apply (div_eq_iff (pow_ne_zero 2 hb)).2
      exact sub_eq_zero.mp eqn
  · rintro ⟨rfl, rfl⟩
    simp

def form (d ℓ a b : ℤ) : ℤ := a^2 - d*a*b - 2*ℓ*b^2

/-- The physical norm and the same form on a lattice vector,
after clearing the two scales. -/
theorem lattice_identity (d ℓ B e a b : ℤ) :
    B^2 * form d ℓ a b - b^2 * form d ℓ e B =
      (a*B-b*e) * (a*B+b*e-d*b*B) := by
  unfold form
  ring

theorem reduced_norm (d ℓ s a b : ℤ) :
    form d ℓ (s*a) (s*b) = s^2 * form d ℓ a b := by
  unfold form
  ring

#print axioms adjacent_iff
#print axioms nonsquare_iff
#print axioms lattice_identity
#print axioms reduced_norm

end MO212985.EndpointResidues
