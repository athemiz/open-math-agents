import LimiteInferiorQuintoEncontro

namespace OMA.S_mo_212985.LowerFactors.Range.BeforeSixth

open Progress

theorem fifth_start_nonprime : ¬ (419791181 : ℕ).Prime :=
  Nat.not_prime_mul (a := 31) (b := 13541651) (by decide) (by decide)

theorem fifth_lower_at_start : others (419791181 : ℤ) = total (408795555 : ℤ) :=
  Fifth.fifth_lower_eq

theorem fifth_start_prime_sum : primes (419791181 : ℤ) = 4555414934306181 := by
  have same : primes (((419791180 : ℕ) + 1 : ℕ) : ℤ) = primes (419791180 : ℕ) := by
    rw [TerminalPrimePower.primes_eq_sum_primesLE, TerminalPrimePower.primes_eq_sum_primesLE,
      Nat.primesLE_succ, if_neg fifth_start_nonprime]
  exact same.trans Fifth.checked_before_fifth.known

/-- The anchor itself is triangular. The state excludes only strictly later cuts. -/
theorem start_after_fifth : State 419791181 419791181 4555414934306181 :=
  ⟨fifth_start_prime_sum, by omega⟩

#print axioms fifth_lower_at_start
#print axioms start_after_fifth

end OMA.S_mo_212985.LowerFactors.Range.BeforeSixth
