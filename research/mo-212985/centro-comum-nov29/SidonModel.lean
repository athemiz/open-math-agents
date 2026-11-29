import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Tactic

namespace SidonModel

variable {K : Type*} [Field K]

/-- The two-term model at a scaled argument. -/
def model (scale x c a : K) : K := scale * (x * a + c / (x * a))

theorem model_determinant (scale x c a b : K) (hx : x ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    model scale x c 1 * model scale x c (a * b) -
      model scale x c a * model scale x c b =
        scale ^ 2 * c * (a - a⁻¹) * (b - b⁻¹) := by
  simp only [model, mul_one]
  field_simp [hx, ha, hb]
  ring

/-- The determinant for the offsets `0, i, j, i + j`, including `i = j`. -/
theorem model_determinant_at_powers (scale x c α : K) (i j : ℕ) (hx : x ≠ 0) (hα : α ≠ 0) :
    model scale x c 1 * model scale x c (α ^ (i + j)) -
      model scale x c (α ^ i) * model scale x c (α ^ j) =
        scale ^ 2 * c * (α ^ i - (α ^ i)⁻¹) * (α ^ j - (α ^ j)⁻¹) := by
  rw [pow_add]
  exact model_determinant scale x c _ _ hx (pow_ne_zero i hα) (pow_ne_zero j hα)

section Algebra

open Polynomial

variable {F : Type*} [Field F] [Algebra F K]

/-- Clearing the negative powers gives a polynomial with leading coefficient `c`. -/
theorem mixed_term_ne_algebraMap {α : K} (hα : Transcendental F α)
    {c : F} (hc : c ≠ 0) {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (m : F) :
    algebraMap F K c * (α ^ i - (α ^ i)⁻¹) * (α ^ j - (α ^ j)⁻¹) ≠
      algebraMap F K m := by
  intro heq
  have hα₀ : α ≠ 0 := by
    rintro rfl
    exact hα (isAlgebraic_zero (R := F))
  let f : F[X] := C c * (X ^ (2 * i + 2 * j) - X ^ (2 * i) - X ^ (2 * j) + 1) -
    C m * X ^ (i + j)
  have hf : f ≠ 0 := by
    have hij : 2 * i + 2 * j ≠ i + j := by omega
    have hcoeff : f.coeff (2 * i + 2 * j) = c := by
      simp [f, coeff_X_pow, coeff_one, hij, ne_of_gt hi, ne_of_gt hj]
    intro hzero
    exact hc (by simpa [hzero] using hcoeff.symm)
  apply hf ((transcendental_iff.mp hα) f ?_)
  simp only [f, map_sub, map_mul, map_add, map_one, aeval_C, aeval_X_pow, two_mul, pow_add]
  field_simp [pow_ne_zero i hα₀, pow_ne_zero j hα₀] at heq
  linear_combination heq

/-- The mixed term is transcendental over the coefficient field. -/
theorem mixed_term_transcendental {α : K} (hα : Transcendental F α)
    {c : F} (hc : c ≠ 0) {i j : ℕ} (hi : 0 < i) (hj : 0 < j) :
    Transcendental F (algebraMap F K c * (α ^ i - (α ^ i)⁻¹) * (α ^ j - (α ^ j)⁻¹)) := by
  let y : K := algebraMap F K c * (α ^ i - (α ^ i)⁻¹) * (α ^ j - (α ^ j)⁻¹)
  change Transcendental F y
  intro hy
  let E := IntermediateField.adjoin F ({y} : Set K)
  let _ : Algebra.IsAlgebraic F E := IntermediateField.isAlgebraic_adjoin_simple hy.isIntegral
  have hαE : Transcendental E α := hα.extendScalars E
  let yE : E := ⟨y, IntermediateField.subset_adjoin F _ (Set.mem_singleton y)⟩
  have hcE : algebraMap F E c ≠ 0 := by
    intro hz
    exact hc ((algebraMap F E).injective (by simpa using hz))
  apply mixed_term_ne_algebraMap hαE hcE hi hj yE
  change y = y
  rfl

end Algebra

#print axioms model_determinant
#print axioms model_determinant_at_powers
#print axioms mixed_term_ne_algebraMap
#print axioms mixed_term_transcendental

end SidonModel
