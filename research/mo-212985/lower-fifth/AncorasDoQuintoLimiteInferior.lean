import LimiteInferiorQuartoEncontro

namespace OMA.S_mo_212985.LowerFactors.Range.Fifth

open Progress

theorem start_at_305m : State 305000000 305000000 2445116662950713 :=
  ⟨Fourth.checked_through_305m.known, by omega⟩

theorem clear_before_fifth_of_state
    (state : State 305000000 419791180 4555414934306181)
    {b t : ℕ} (lo : 305000000 ≤ b) (hi : b ≤ 419791180) (np : ¬b.Prime) :
    others (b : ℤ) ≠ total (t : ℤ) := by
  by_cases initial : b = 305000000
  · subst b
    intro hit
    have h := (Fourth.classify_fourth_lower_interval (t := t) (by decide) (by decide) np).mp hit
    omega
  · exact state.clear b (by omega) hi np t

theorem fifth_lower_eq_of_state (state : State 305000000 419791180 4555414934306181) :
    others (419791181 : ℤ) = total (408795555 : ℤ) := by
  have composite : ¬ (419791180+1 : ℕ).Prime :=
    Nat.not_prime_mul (a := 31) (b := 13541651) (by decide) (by decide)
  have same : primes (((419791180 : ℕ)+1 : ℕ) : ℤ) = primes (419791180 : ℕ) := by
    rw [TerminalPrimePower.primes_eq_sum_primesLE, TerminalPrimePower.primes_eq_sum_primesLE,
      Nat.primesLE_succ, if_neg composite]
  have h := same.trans state.known
  change primes (419791181 : ℤ) = 4555414934306181 at h
  have atB := twice_total 419791181
  have atT := twice_total 408795555
  norm_num at atB atT
  linarith only [partition 419791181, atB, atT, h]

#print axioms clear_before_fifth_of_state
#print axioms fifth_lower_eq_of_state

end OMA.S_mo_212985.LowerFactors.Range.Fifth
