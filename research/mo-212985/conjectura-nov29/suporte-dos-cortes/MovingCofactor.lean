import Mathlib.Tactic

namespace MO212985.MovingCofactor

/-- The exact equality obtained when the rational approximation is forced to be integral. -/
theorem power_identity (u β γ α h N S ε : ℤ)
    (exact_value : u * (β ^ 3 * S - 16 * h * γ ^ 2) = -16 * ε * α * β * γ ^ 2)
    (lower_gap : u * h = α * γ * N - ε * α * β) :
    u * β ^ 3 * S = 16 * α * γ ^ 3 * N - 32 * ε * α * β * γ ^ 2 := by
  linear_combination exact_value + 16 * γ ^ 2 * lower_gap

/-- With N and S powers of the same base, their common power divides the small term. -/
theorem common_divisor (u β γ α h N S ε d : ℤ)
    (exact_value : u * (β ^ 3 * S - 16 * h * γ ^ 2) = -16 * ε * α * β * γ ^ 2)
    (lower_gap : u * h = α * γ * N - ε * α * β)
    (divN : d ∣ N) (divS : d ∣ S) :
    d ∣ 32 * ε * α * β * γ ^ 2 := by
  have identity := power_identity u β γ α h N S ε exact_value lower_gap
  have rearranged : 32 * ε * α * β * γ ^ 2 =
      16 * α * γ ^ 3 * N - u * β ^ 3 * S := by
    linear_combination identity
  rw [rearranged]
  exact dvd_sub (dvd_mul_of_dvd_right divN _) (dvd_mul_of_dvd_right divS _)

#print axioms power_identity
#print axioms common_divisor

end MO212985.MovingCofactor
