import RestosPequenos

namespace OMA.S_mo_212985.TerminalRemainder

open Progress TwoSquareTest

/-- At an individual prime, the only nonzero multiples that can pass are
the two small exceptions. This conclusion is unconditional. -/
theorem terminal_test_at_prime (p : ℕ) (pp : p.Prime) :
    (p : ℤ) ∣ remainderValue (primes p) ↔
      remainderValue (primes p) = 0 ∨ p = 2 ∨ p = 13 := by
  by_cases small : p ≤ 2000
  · constructor
    · intro hd
      rcases (remainder_dvd_iff_le_2000 p pp small).mp hd with h | h | h
      · exact Or.inr (Or.inl h)
      · subst p
        exact Or.inl remainder_at_11
      · exact Or.inr (Or.inr h)
    · rintro (zero | two | thirteen)
      · rw [zero]
        exact dvd_zero _
      · exact (remainder_dvd_iff_le_2000 p pp small).mpr (Or.inl two)
      · exact (remainder_dvd_iff_le_2000 p pp small).mpr (Or.inr (Or.inr thirteen))
  · have span := sum_endpoints_of_bound TerminalBound.wheel_bound_1000 p
      (by omega) (by omega)
    have positive : 0 < primes p := by have := positive_prefix p pp; omega
    rw [dvd_iff_zero_of_span positive span]
    omega

/-- The three terminal primes passing the divisibility test would be exactly
2, 11 and 13 if and only if the three original prefix sums share only 28. -/
theorem terminal_primes :
    integerSums ∩ nonprimeSums ∩ primeSums = {28} ↔
      ∀ p : ℕ, p.Prime → ((p : ℤ) ∣ remainderValue (primes p) ↔
        p = 2 ∨ p = 11 ∨ p = 13) := by
  constructor
  · intro solved p pp
    by_cases small : p ≤ 2000
    · exact remainder_dvd_iff_le_2000 p pp small
    have span := sum_endpoints_of_bound TerminalBound.wheel_bound_1000 p
      (by omega) (by omega)
    have no := not_dvd_of_unique solved p pp (by omega) span
    constructor
    · exact fun h => (no h).elim
    · intro h
      omega
  · intro classification
    apply conjecture_terminal_remainder.mpr
    intro p pp large div
    have small := (classification p pp).mp div
    omega

end OMA.S_mo_212985.TerminalRemainder

#print axioms OMA.S_mo_212985.TerminalRemainder.terminal_primes
#print axioms OMA.S_mo_212985.TerminalRemainder.terminal_test_at_prime
