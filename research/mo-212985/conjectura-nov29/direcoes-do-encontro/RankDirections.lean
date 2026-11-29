import Mathlib.Tactic

namespace MO212985.RankDirections

/-- Rearrange simultaneous secant constraints after fixing the primitive direction. -/
theorem multiplicity_bounds (v k g k₀ l u a b : ℝ) :
    (l + a * (k*g-k₀) ≤ v*g ∧ v*g ≤ u + b * (k*g-k₀)) ↔
      ((v-a*k)*g ≥ l-a*k₀ ∧ (b*k-v)*g ≥ b*k₀-u) := by
  constructor <;> rintro ⟨h₁,h₂⟩ <;>
    constructor <;> linarith only [h₁,h₂]

/-- The height label and the normalized prime-rank increment determine the
normalized nonprime-rank increment. Here u = j/n and v = k/n. -/
theorem label_coordinates (u v z : ℚ) :
    (u+1)^2-u^2-v^2=4*z ↔ u=(4*z+v^2-1)/2 := by
  constructor <;> intro h <;> linarith only [h]

/-- The linear form furnished by the common-denominator congruence has only
the two rational approximation errors as inputs. -/
theorem cancelled_constant (q h₀ h₁ h₂ v₁ v₂ x₁ x₂ : ℝ)
    (h : q*h₀+h₁*v₁+h₂*v₂=0) :
    q*(h₀+h₁*x₁+h₂*x₂)=h₁*(q*x₁-v₁)+h₂*(q*x₂-v₂) := by
  linear_combination h

#print axioms multiplicity_bounds
#print axioms label_coordinates
#print axioms cancelled_constant

end MO212985.RankDirections
