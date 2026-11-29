import Reducao

namespace OMA.S_mo_212985.Progress

/-- The 24th positive square triangular value misses the nonprime-prefix jump
    at this even cutoff. Its weighted prime sum is the numerical input. -/
theorem square24_target_excluded
    (prime_sum : primes 597877151594666138 = 4421148537690436023562915025365227) :
    (174307395661785261331787346182798400 : ℤ) ∉ integerSums ∩ nonprimeSums ∩ primeSums := by
  refine nonprime_bracket 597877151594666137 _ _ ?_ prime_sum ?_ ?_
  · intro hp
    have factor : 2 ∣ (597877151594666137 + 1 : ℕ) := ⟨298938575797333069, by decide⟩
    rcases (Nat.dvd_prime hp).mp factor with h | h <;> omega
  · norm_num
  · norm_num

#print axioms square24_target_excluded

end OMA.S_mo_212985.Progress
