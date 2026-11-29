import CertificadoCemMilhoes

namespace OMA.S_mo_212985.LowerFactors.Range.Fourth

open Progress

private theorem same_prime_sum_of_composite_succ {b : ℕ} (hn : ¬(b+1).Prime) :
    primes ((b+1 : ℕ) : ℤ) = primes (b : ℤ) := by
  rw [TerminalPrimePower.primes_eq_sum_primesLE, TerminalPrimePower.primes_eq_sum_primesLE,
    Nat.primesLE_succ, if_neg hn]

theorem start_at_hundred_million : State 100000000 100000000 279209790387276 := by
  have composite : ¬ (99999999+1 : ℕ).Prime :=
    Nat.not_prime_mul (a := 2) (b := 50000000) (by decide) (by decide)
  refine ⟨?_, by omega⟩
  exact (same_prime_sum_of_composite_succ (b := 99999999) composite).trans
    AfterThird.checked_through_99999999.known

theorem start_at_fourth (before : State 100000000 304770374 2441520842299055) :
    State 304770375 304770375 2441520842299055 := by
  have composite : ¬ (304770374+1 : ℕ).Prime :=
    Nat.not_prime_mul (a := 5) (b := 60954075) (by decide) (by decide)
  refine ⟨?_, by omega⟩
  exact (same_prime_sum_of_composite_succ (b := 304770374) composite).trans before.known

theorem fourth_lower_of_state (before : State 100000000 304770374 2441520842299055) :
    others (304770375 : ℤ) = total (296651209 : ℤ) := by
  have h := (start_at_fourth before).known
  change primes (304770375 : ℤ) = 2441520842299055 at h
  have triB := twice_total 304770375
  have triT := twice_total 296651209
  norm_num at triB triT
  linarith only [partition 304770375, triB, triT, h]

theorem endpoint_of_state (after : State 304770375 304999999 2445116662950713) :
    others (305000000 : ℤ) = 44067383489549287 := by
  have composite : ¬ (304999999+1 : ℕ).Prime :=
    Nat.not_prime_mul (a := 2) (b := 152500000) (by decide) (by decide)
  have h := (same_prime_sum_of_composite_succ (b := 304999999) composite).trans after.known
  change primes (305000000 : ℤ) = 2445116662950713 at h
  have tri := twice_total 305000000
  norm_num at tri
  linarith only [partition 305000000, tri, h]

private theorem total_mono : Monotone total := by
  intro i j order
  unfold total
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.Icc_subset_Icc_right order
  · intro n hn _
    have := (Finset.mem_Icc.mp hn).1
    omega

theorem extend_through_305m (after : State 304770375 304999999 2445116662950713) :
    State 304770375 305000000 2445116662950713 := by
  have composite : ¬ (304999999+1 : ℕ).Prime :=
    Nat.not_prime_mul (a := 2) (b := 152500000) (by decide) (by decide)
  refine ⟨(same_prime_sum_of_composite_succ (b := 304999999) composite).trans after.known, ?_⟩
  intro b lower upper np t hit
  by_cases prior : b ≤ 304999999
  · exact after.clear b lower prior np t hit
  have eq : b = 305000000 := by omega
  subst b
  change others (305000000 : ℤ) = total (t : ℤ) at hit
  rw [endpoint_of_state after] at hit
  have lt := twice_total 296875001
  have gt := twice_total 296875002
  norm_num at lt gt
  by_cases small : t ≤ 296875001
  · have g := total_mono (show (t : ℤ) ≤ 296875001 by omega)
    linarith
  · have g := total_mono (show (296875002 : ℤ) ≤ (t : ℤ) by omega)
    linarith

theorem classify_of_states
    (before : State 100000000 304770374 2441520842299055)
    (after : State 304770375 304999999 2445116662950713)
    {b t : ℕ} (low : 100000000 ≤ b) (high : b ≤ 305000000) (np : ¬b.Prime) :
    others (b : ℤ) = total (t : ℤ) ↔ b = 304770375 ∧ t = 296651209 := by
  constructor
  · intro hit
    have blo : 100000000 < b := by
      by_contra! tooLow
      have eq : b = 100000000 := by omega
      subst b
      have initial := AfterThird.endpoint_at_hundred_million AfterThird.checked_through_99999999
      change others (100000000 : ℤ) = total (t : ℤ) at hit
      rw [initial] at hit
      have lt := twice_total 97167795
      have gt := twice_total 97167796
      norm_num at lt gt
      by_cases small : t ≤ 97167795
      · have g := total_mono (show (t : ℤ) ≤ 97167795 by omega)
        linarith
      · have g := total_mono (show (97167796 : ℤ) ≤ (t : ℤ) by omega)
        linarith
    by_cases prior : b ≤ 304770374
    · exact False.elim (before.clear b blo prior np t hit)
    by_cases later : 304770375 < b
    · exact False.elim ((extend_through_305m after).clear b later high np t hit)
    have eq : b = 304770375 := by omega
    subst b
    refine ⟨rfl, ?_⟩
    have ht : total (t : ℤ) = total (296651209 : ℤ) :=
      hit.symm.trans (fourth_lower_of_state before)
    have tt := twice_total t
    have tf := twice_total 296651209
    norm_num at tf
    have factor : ((t : ℤ) - 296651209) * ((t : ℤ) + 296651210) = 0 := by
      nlinarith only [tt, tf, ht]
    rcases mul_eq_zero.mp factor with eq | eq <;> omega
  · rintro ⟨rfl, rfl⟩
    exact fourth_lower_of_state before

private theorem same_other_sum_of_prime_succ {b : ℕ} (hp : (b+1).Prime) :
    others ((b+1 : ℕ) : ℤ) = others (b : ℤ) := by
  have fresh : b+1 ∉ Nat.primesLE b := by simp [Nat.mem_primesLE]
  have sum :
      primes ((b+1 : ℕ) : ℤ) = primes (b : ℤ) + ((b+1 : ℕ) : ℤ) := by
    rw [TerminalPrimePower.primes_eq_sum_primesLE, TerminalPrimePower.primes_eq_sum_primesLE,
      Nat.primesLE_succ, if_pos hp, Finset.sum_insert fresh, add_comm]
  have left := twice_total (b+1)
  have right := twice_total b
  push_cast at sum left ⊢
  nlinarith only [partition ((b : ℤ)+1), partition (b : ℤ), sum, left, right]

theorem classify_all_cuts_of_states
    (before : State 100000000 304770374 2441520842299055)
    (after : State 304770375 304999999 2445116662950713)
    {b t : ℕ} (low : 100000000 ≤ b) (high : b ≤ 305000000) :
    others (b : ℤ) = total (t : ℤ) ↔ b = 304770375 ∧ t = 296651209 := by
  by_cases hp : b.Prime
  · constructor
    · intro hit
      have atStart : ¬ (100000000 : ℕ).Prime :=
        Nat.not_prime_mul (a := 2) (b := 50000000) (by decide) (by decide)
      have earlier : 100000000 ≤ b-1 := by
        by_contra! impossible
        exact atStart ((show b = 100000000 by omega) ▸ hp)
      have bOdd := hp.eq_two_or_odd.resolve_left (by omega)
      have prevComposite : ¬ (b-1).Prime := by
        intro prevPrime
        rcases prevPrime.eq_two_or_odd with two | odd <;> omega
      have suc : b-1+1=b := by omega
      have same := same_other_sum_of_prime_succ (b := b-1) (by simpa only [suc] using hp)
      rw [suc] at same
      have ⟨cut, _⟩ := (classify_of_states before after earlier (by omega) prevComposite).mp
        (same.symm.trans hit)
      omega
    · rintro ⟨rfl, rfl⟩
      exact fourth_lower_of_state before
  · exact classify_of_states before after low high hp

#print axioms classify_all_cuts_of_states

end OMA.S_mo_212985.LowerFactors.Range.Fourth
