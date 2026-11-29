import BaseDaProva
import Mathlib.Tactic

namespace OMA.S_mo_212985.NeighborDivisibility

open Progress

/-- A weighted difference of two interval sums inherits the two divisibilities. -/
theorem weighted_divisibility {s₁ s₂ w₁ w₂ d₁ d₂ m : ℤ}
    (first : d₁ ∣ s₁) (second : d₂ ∣ s₂)
    (m₁ : m ∣ w₁ * d₂) (m₂ : m ∣ w₂ * d₁) :
    m ∣ w₁ * s₂ - w₂ * s₁ := by
  obtain ⟨r₁, rfl⟩ := first
  obtain ⟨r₂, rfl⟩ := second
  simpa only [mul_assoc] using
    dvd_sub (dvd_mul_of_dvd_left m₁ r₂) (dvd_mul_of_dvd_left m₂ r₁)

/-- Two actual neighboring prefixes can exclude the center using their common factors with
the target and the local interval sums. The two intervals can lie on either side. -/
theorem genuine_neighbor_exclusion {p q₁ q₂ t s₁ s₂ w₁ w₂ d₁ d₂ m : ℤ}
    (target₁ : d₁ ∣ total t) (target₂ : d₂ ∣ total t)
    (neighbor₁ : d₁ ∣ primes q₁) (neighbor₂ : d₂ ∣ primes q₂)
    (local₁ : s₁ = primes q₁ - primes p ∨ s₁ = primes p - primes q₁)
    (local₂ : s₂ = primes q₂ - primes p ∨ s₂ = primes p - primes q₂)
    (m₁ : m ∣ w₁ * d₂) (m₂ : m ∣ w₂ * d₁)
    (nonzero : w₁ * s₂ - w₂ * s₁ ≠ 0)
    (small : |w₁ * s₂ - w₂ * s₁| < m) : primes p ≠ total t := by
  intro equality
  have first : d₁ ∣ s₁ := by
    rcases local₁ with h | h
    · rw [h, equality]
      exact dvd_sub neighbor₁ target₁
    · rw [h, equality]
      exact dvd_sub target₁ neighbor₁
  have second : d₂ ∣ s₂ := by
    rcases local₂ with h | h
    · rw [h, equality]
      exact dvd_sub neighbor₂ target₂
    · rw [h, equality]
      exact dvd_sub target₂ neighbor₂
  obtain ⟨v, hv⟩ := weighted_divisibility first second m₁ m₂
  have hv' : v ≠ 0 := by
    intro h
    apply nonzero
    rw [hv, h, mul_zero]
  have hm : 0 ≤ m := le_trans (abs_nonneg _) (le_of_lt small)
  have habs : (1 : ℤ) ≤ |v| := by
    by_cases h : 0 ≤ v
    · rw [abs_of_nonneg h]
      omega
    · rw [abs_of_neg (by omega)]
      omega
  have product := mul_le_mul_of_nonneg_left habs hm
  rw [hv, abs_mul, abs_of_nonneg hm] at small
  rw [mul_one] at product
  exact (not_lt_of_ge product) small

#print axioms weighted_divisibility
#print axioms genuine_neighbor_exclusion

end OMA.S_mo_212985.NeighborDivisibility
