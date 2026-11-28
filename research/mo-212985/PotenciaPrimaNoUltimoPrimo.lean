import BaseDaProva

namespace OMA.S_mo_212985.TerminalPrimePower

theorem even_odd_factors_of_prime_power {e o r k : ℕ}
    (he : Even e) (ho : Odd o) (ho_large : 2 < o) (hr : r.Prime)
    (product : e * o = 2 * r ^ k) : ∃ i j : ℕ, e = 2 * r ^ i ∧ o = r ^ j ∧ 3 ≤ r := by
  obtain ⟨half, hhalf⟩ := he.two_dvd
  rw [hhalf, Nat.mul_assoc] at product
  have core := Nat.eq_of_mul_eq_mul_left (by decide : (0 : ℕ) < 2) product
  have dh : half ∣ r ^ k := ⟨o, core.symm⟩
  have do' : o ∣ r ^ k := ⟨half, by simpa only [Nat.mul_comm] using core.symm⟩
  obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow hr).mp dh
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hr).mp do'
  have jpos : 1 ≤ j := by
    by_contra! bad
    have jzero : j = 0 := by omega
    simp only [jzero, pow_zero] at hj
    omega
  have not_two : r ≠ 2 := by
    intro h2
    have d := Nat.pow_dvd_pow 2 jpos
    apply ho.not_two_dvd_nat
    simpa only [hj, h2, pow_one] using d
  exact ⟨i, j, hhalf.trans (congrArg (2 * ·) hi), hj, by have := hr.two_le; omega⟩

theorem three_mul_pow_le {r i j : ℕ} (r3 : 3 ≤ r) (hij : i < j) :
    3 * r ^ i ≤ r ^ j := by
  calc
    3 * r ^ i ≤ r * r ^ i := Nat.mul_le_mul_right _ r3
    _ = r ^ (i + 1) := by rw [pow_succ, Nat.mul_comm]
    _ ≤ r ^ j := Nat.pow_le_pow_right (by omega) (by omega)

/-- The half-product of opposite-parity factors with ratio strictly between
one and three halves cannot be a prime power. -/
theorem no_prime_power_of_close_factors {low high value r k : ℕ}
    (low_large : 2 < low) (order : low < high) (close : 2 * high < 3 * low)
    (parity : (Even low ∧ Odd high) ∨ (Odd low ∧ Even high))
    (product : 2 * value = low * high) (hr : r.Prime) : value ≠ r ^ k := by
  intro equality
  have factors : low * high = 2 * r ^ k := by rw [← equality, product]
  rcases parity with ⟨elow, ohigh⟩ | ⟨olow, ehigh⟩
  · obtain ⟨i, j, hl, hh, r3⟩ := even_odd_factors_of_prime_power elow ohigh
      (low_large.trans order) hr factors
    have lt : i < j := by
      by_contra! bad
      have pows := Nat.pow_le_pow_right hr.pos bad
      omega
    have powerGap := three_mul_pow_le r3 lt
    omega
  · obtain ⟨i, j, hh, hl, r3⟩ := even_odd_factors_of_prime_power ehigh olow low_large hr
      (by simpa only [Nat.mul_comm high low] using factors)
    have le : j ≤ i := by
      by_contra! bad
      have powerGap := three_mul_pow_le r3 bad
      omega
    have pows := Nat.pow_le_pow_right hr.pos le
    omega

theorem opposite_parity {p t : ℕ} (order : t ≤ p) :
    (Even (p - t) ∧ Odd (p + t + 1)) ∨ (Odd (p - t) ∧ Even (p + t + 1)) := by
  simp only [even_iff_two_dvd, Nat.dvd_iff_mod_eq_zero, Nat.odd_iff]
  have sum : (p - t) + (p + t + 1) = 2 * p + 1 := by omega
  have residues := congrArg (· % 2) sum
  rw [Nat.add_mod] at residues
  omega

open Progress

/-- A triangular difference with well-separated indices is never a power of a prime. -/
theorem triangular_difference_not_prime_power {p t r k : ℕ} (ht : 1 ≤ t)
    (separated : 5 * t + 3 ≤ p) (hr : r.Prime) :
    total (p : ℤ) - total (t : ℤ) ≠ (r : ℤ) ^ k := by
  intro equality
  have htp : t ≤ p := by omega
  have product : (2 : ℤ) * (r : ℤ) ^ k = ((p - t : ℕ) : ℤ) * ((p + t + 1 : ℕ) : ℤ) := by
    rw [← equality, Nat.cast_sub htp, Nat.cast_add, Nat.cast_add, Nat.cast_one]
    nlinarith only [twice_total p, twice_total t]
  have product_nat : 2 * r ^ k = (p - t) * (p + t + 1) := by exact_mod_cast product
  exact no_prime_power_of_close_factors (by omega) (by omega) (by omega)
    (opposite_parity htp) product_nat hr rfl

/-- At a triangular prime prefix, the nonprime sum is the triangular difference. -/
theorem nonprime_prefix_not_prime_power {p t r k : ℕ} (ht : 1 ≤ t)
    (separated : 5 * t + 3 ≤ p) (hit : total (t : ℤ) = primes (p : ℤ)) (hr : r.Prime) :
    others (p : ℤ) ≠ (r : ℤ) ^ k := by
  have difference : others (p : ℤ) = total (p : ℤ) - total (t : ℤ) := by
    rw [hit]
    linarith only [partition (p : ℤ)]
  rw [difference]
  exact triangular_difference_not_prime_power ht separated hr

/-- The same application in terms of Mathlib's prime-power predicate. -/
theorem nonprime_prefix_not_isPrimePow {p t : ℕ} (ht : 1 ≤ t)
    (separated : 5 * t + 3 ≤ p) (hit : total (t : ℤ) = primes (p : ℤ)) :
    ¬IsPrimePow (others (p : ℤ)).toNat := by
  intro primePower
  obtain ⟨r, k, hr, _, value⟩ := (isPrimePow_nat_iff _).mp primePower
  have nonnegative : 0 ≤ others (p : ℤ) := by
    unfold others
    exact Finset.sum_nonneg fun _ hi =>
      (by decide : (0 : ℤ) ≤ 1).trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).1
  have equality : (r : ℤ) ^ k = others (p : ℤ) := calc
    (r : ℤ) ^ k = ((r ^ k : ℕ) : ℤ) := by norm_cast
    _ = ((others (p : ℤ)).toNat : ℤ) := congrArg (fun n : ℕ => (n : ℤ)) value
    _ = others (p : ℤ) := Int.toNat_of_nonneg nonnegative
  exact nonprime_prefix_not_prime_power ht separated hit hr equality.symm

private theorem primes_le_index_mul_count (p : ℕ) :
    primes (p : ℤ) ≤ (p : ℤ) * (p.primeCounting : ℤ) := by
  let embed : ℕ ↪ ℤ := ⟨fun n => (n : ℤ), Nat.cast_injective⟩
  have same : (Nat.primesLE p).map embed =
      (Finset.Icc (2 : ℤ) (p : ℤ)).filter fun z => z.toNat.Prime := by
    ext z
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_Icc, Nat.mem_primesLE]
    constructor
    · rintro ⟨n, ⟨below, np⟩, rfl⟩
      change (2 ≤ (n : ℤ) ∧ (n : ℤ) ≤ (p : ℤ)) ∧ (n : ℤ).toNat.Prime
      exact ⟨⟨by exact_mod_cast np.two_le, by exact_mod_cast below⟩, by simpa⟩
    · rintro ⟨⟨lo, hi⟩, zp⟩
      have nonnegative : 0 ≤ z := by omega
      exact ⟨z.toNat, ⟨by omega, zp⟩, Int.toNat_of_nonneg nonnegative⟩
  rw [primes, ← same, Finset.sum_map]
  calc
    ∑ n ∈ Nat.primesLE p, (embed n : ℤ) ≤ ∑ _n ∈ Nat.primesLE p, (p : ℤ) := by
      apply Finset.sum_le_sum
      intro n hn
      change (n : ℤ) ≤ (p : ℤ)
      exact_mod_cast Nat.le_of_mem_primesLE hn
    _ = (p : ℤ) * (p.primeCounting : ℤ) := by simp [mul_comm]

private theorem prime_counting_large {p : ℕ} (large : 2 ^ 201 ≤ p) :
    50 * p.primeCounting ≤ p := by
  have hone : 1 < p := (by decide : 1 < (2 : ℕ) ^ 201).trans_le large
  have hp : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hone
  have log2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have log4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have logLower := Real.log_le_log (x := (2 : ℝ) ^ 201) (by positivity)
    (show (2 : ℝ) ^ 201 ≤ (p : ℝ) by exact_mod_cast large)
  rw [Real.log_pow] at logLower
  norm_num at logLower
  have rootLog := Real.log_sqrt (show (0 : ℝ) ≤ (p : ℝ) by positivity)
  have rootLogPos : 0 < Real.log (Real.sqrt (p : ℝ)) := by
    linarith only [log2pos, logLower, rootLog]
  have mainTerm : Real.log 4 * (p : ℝ) / Real.log (Real.sqrt (p : ℝ)) ≤ 4 * (p : ℝ) / 201 := by
    apply (div_le_iff₀ rootLogPos).2
    have hlog : (201 : ℝ) * Real.log 2 / 2 ≤ Real.log (Real.sqrt (p : ℝ)) := by
      linarith only [logLower, rootLog]
    have prod := mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ 4 * (p : ℝ) / 201 by positivity)
    rw [log4]
    nlinarith only [prod]
  have squareBound : (10050 : ℕ) ^ 2 ≤ p := (by decide : 10050 ^ 2 ≤ (2 : ℕ) ^ 201).trans large
  have rootBound : (10050 : ℝ) ≤ Real.sqrt (p : ℝ) := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).2
    exact_mod_cast squareBound
  have rootTerm : Real.sqrt (p : ℝ) ≤ (p : ℝ) / 10050 := by
    have prod := mul_le_mul_of_nonneg_right rootBound (Real.sqrt_nonneg (p : ℝ))
    rw [Real.mul_self_sqrt (by positivity)] at prod
    linarith only [prod]
  have bound := Chebyshev.pi_le_log4_mul_div hp
  rw [Nat.floor_natCast] at bound
  have result : (50 : ℝ) * (p.primeCounting : ℝ) ≤ (p : ℝ) := by
    linarith only [bound, mainTerm, rootTerm]
  exact_mod_cast result

/-- Above an explicit threshold, Chebyshev's bound supplies the separation
for every triangular prime prefix. -/
theorem terminal_separation_large {p t : ℕ} (ht : 1 ≤ t) (large : 2 ^ 201 ≤ p)
    (hit : total (t : ℤ) = primes (p : ℤ)) : 5 * t + 3 ≤ p := by
  have count : 50 * (p.primeCounting : ℤ) ≤ (p : ℤ) := by
    exact_mod_cast (prime_counting_large large)
  have countProduct := mul_le_mul_of_nonneg_left count (show (0 : ℤ) ≤ (p : ℤ) by positivity)
  have bound : (25 : ℤ) * (t : ℤ) * (t + 1) ≤ (p : ℤ) ^ 2 := by
    nlinarith only [primes_le_index_mul_count p, countProduct, twice_total t, hit]
  by_contra! small
  have le : (p : ℤ) ≤ 5 * (t : ℤ) + 2 := by omega
  have squares : (p : ℤ) ^ 2 ≤ (5 * (t : ℤ) + 2) ^ 2 := by
    simpa only [pow_two] using mul_le_mul le le (by positivity) (by positivity)
  have htInt : (1 : ℤ) ≤ (t : ℤ) := by exact_mod_cast ht
  nlinarith only [squares, bound, htInt]

/-- The nonprime sum at a sufficiently large triangular prime prefix is not a prime power. -/
theorem nonprime_prefix_not_isPrimePow_large {p t : ℕ} (ht : 1 ≤ t) (large : 2 ^ 201 ≤ p)
    (hit : total (t : ℤ) = primes (p : ℤ)) : ¬IsPrimePow (others (p : ℤ)).toNat :=
  nonprime_prefix_not_isPrimePow ht (terminal_separation_large ht large hit) hit

end OMA.S_mo_212985.TerminalPrimePower

#print axioms OMA.S_mo_212985.TerminalPrimePower.no_prime_power_of_close_factors
#print axioms OMA.S_mo_212985.TerminalPrimePower.triangular_difference_not_prime_power
#print axioms OMA.S_mo_212985.TerminalPrimePower.nonprime_prefix_not_prime_power
#print axioms OMA.S_mo_212985.TerminalPrimePower.nonprime_prefix_not_isPrimePow
#print axioms OMA.S_mo_212985.TerminalPrimePower.terminal_separation_large
#print axioms OMA.S_mo_212985.TerminalPrimePower.nonprime_prefix_not_isPrimePow_large
