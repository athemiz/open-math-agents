import RazoesDaPotenciaPrima

namespace OMA.S_mo_212985.TerminalPrimePower

open Progress

/-- Reindex the project's integer sum by Mathlib's finite set of natural primes. -/
theorem primes_eq_sum_primesLE (p : ℕ) :
    primes (p : ℤ) = ∑ n ∈ Nat.primesLE p, (n : ℤ) := by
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
  rw [primes, ← same, Finset.sum_map]; rfl

private theorem log_four : Real.log 4 = 2 * Real.log 2 := by
  rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
  norm_num

private theorem mul_log_le_mul_log {x y : ℝ} (hx : 3 ≤ x) (order : x ≤ y) :
    x * Real.log y ≤ y * Real.log x := by
  have xpos : 0 < x := by linarith
  have ypos : 0 < y := xpos.trans_le order
  have logx : 1 ≤ Real.log x := by
    apply le_trans _ (Real.log_le_log (by norm_num) hx)
    linarith only [Real.log_three_gt_d9]
  have quot : 1 ≤ y / x := (le_div_iff₀ xpos).2 (by simpa using order)
  have main := Real.log_le_sub_one_of_pos (div_pos ypos xpos)
  rw [Real.log_div ypos.ne' xpos.ne'] at main
  have spread := mul_nonneg (sub_nonneg.mpr quot) (sub_nonneg.mpr logx)
  have result : Real.log y ≤ (y / x) * Real.log x := by nlinarith only [main, spread]
  calc
    x * Real.log y ≤ x * ((y / x) * Real.log x) := mul_le_mul_of_nonneg_left result xpos.le
    _ = y * Real.log x := by rw [← mul_assoc, mul_div_cancel₀ _ xpos.ne']

private theorem mul_log_le_mul_log_of_nat {n p : ℕ} (hn : 2 ≤ n)
    (hp : 4 ≤ p) (order : n ≤ p) : (n : ℝ) * Real.log (p : ℝ) ≤ (p : ℝ) * Real.log (n : ℝ) := by
  by_cases h : n = 2
  · subst n
    have four := mul_log_le_mul_log (show (3 : ℝ) ≤ 4 by norm_num)
      (show (4 : ℝ) ≤ (p : ℝ) by exact_mod_cast hp)
    rw [log_four] at four
    norm_num
    nlinarith only [four]
  · exact mul_log_le_mul_log (by exact_mod_cast (show 3 ≤ n by omega)) (by exact_mod_cast order)

/-- Chebyshev's bound on theta implies a weighted bound on the sum of primes. -/
theorem prime_sum_le_square_over {p c : ℕ} (hp : 4 ≤ p) (large : 2 ^ (2 * c) ≤ p) :
    (c : ℤ) * primes (p : ℤ) ≤ (p : ℤ) ^ 2 := by
  have primesSum : (primes (p : ℤ) : ℝ) = ∑ n ∈ Nat.primesLE p, (n : ℝ) := by
    rw [primes_eq_sum_primesLE]
    push_cast
    simp only
  have sumNonneg : 0 ≤ (primes (p : ℤ) : ℝ) := by
    rw [primesSum]
    exact Finset.sum_nonneg fun _ _ => by positivity
  have weighted : (∑ n ∈ Nat.primesLE p, (n : ℝ) * Real.log (p : ℝ)) ≤
      ∑ n ∈ Nat.primesLE p, (p : ℝ) * Real.log (n : ℝ) := by
    apply Finset.sum_le_sum
    intro n hn
    exact mul_log_le_mul_log_of_nat (Nat.two_le_of_mem_primesLE hn) hp (Nat.le_of_mem_primesLE hn)
  rw [← Finset.sum_mul, ← Finset.mul_sum, ← primesSum, ← Chebyshev.theta_eq_sum_primesLE_log] at weighted
  have logLower := Real.log_le_log (x := (2 : ℝ) ^ (2 * c)) (by positivity)
    (show (2 : ℝ) ^ (2 * c) ≤ (p : ℝ) by exact_mod_cast large)
  rw [Real.log_pow] at logLower
  push_cast at logLower
  have logBound : (c : ℝ) * Real.log 4 ≤ Real.log (p : ℝ) := by
    rw [log_four]
    nlinarith only [logLower]
  have primeBound : Real.log 4 * ((c : ℝ) * (primes (p : ℤ) : ℝ)) ≤
      Real.log 4 * (p : ℝ) ^ 2 := calc
    Real.log 4 * ((c : ℝ) * (primes (p : ℤ) : ℝ)) =
        (primes (p : ℤ) : ℝ) * ((c : ℝ) * Real.log 4) := by ring
    _ ≤ (primes (p : ℤ) : ℝ) * Real.log (p : ℝ) := mul_le_mul_of_nonneg_left logBound sumNonneg
    _ ≤ (p : ℝ) * Chebyshev.theta (p : ℝ) := weighted
    _ ≤ (p : ℝ) * (Real.log 4 * (p : ℝ)) :=
      mul_le_mul_of_nonneg_left (Chebyshev.theta_le_log4_mul_x (by positivity)) (by positivity)
    _ = Real.log 4 * (p : ℝ) ^ 2 := by ring
  have result := (mul_le_mul_iff_right₀ (Real.log_pos (by norm_num : (1 : ℝ) < 4))).mp primeBound
  exact_mod_cast result

/-- The ratio-two branch cannot occur above the stated explicit height. -/
theorem no_linear_ratio_two_large {p t : ℕ} (ht : 1 ≤ t) (large : 2 ^ 36 ≤ p)
    (hit : total (t : ℤ) = primes (p : ℤ)) : p ≠ 3 * t + 1 := by
  intro eq
  have hp : 4 ≤ p := (by decide : 4 ≤ (2 : ℕ) ^ 36).trans large
  have bound : 18 * primes (p : ℤ) ≤ (p : ℤ) ^ 2 := prime_sum_le_square_over (c := 18) hp large
  have eqZ : (p : ℤ) = 3 * (t : ℤ) + 1 := by exact_mod_cast eq
  rw [← hit, eqZ] at bound
  have htZ : (1 : ℤ) ≤ (t : ℤ) := by exact_mod_cast ht
  nlinarith only [bound, twice_total t, htZ]

/-- The ratio-five-halves branch cannot occur above the stated explicit height. -/
theorem no_linear_ratio_five_halves_large {p t : ℕ} (ht : 1 ≤ t) (large : 2 ^ 22 ≤ p)
    (hit : total (t : ℤ) = primes (p : ℤ)) : 3 * p ≠ 7 * t + 2 := by
  intro eq
  have hp : 4 ≤ p := (by decide : 4 ≤ (2 : ℕ) ^ 22).trans large
  have bound : 11 * primes (p : ℤ) ≤ (p : ℤ) ^ 2 := prime_sum_le_square_over (c := 11) hp large
  have eqZ : 3 * (p : ℤ) = 7 * (t : ℤ) + 2 := by exact_mod_cast eq
  have squareEq := congrArg (fun z : ℤ => z ^ 2) eqZ
  rw [← hit] at bound
  have htZ : (1 : ℤ) ≤ (t : ℤ) := by exact_mod_cast ht
  nlinarith only [squareEq, bound, twice_total t, htZ, sq_nonneg (t : ℤ)]

/-- Only the ratio-three-halves branch survives above `2^36`. -/
theorem terminal_prime_power_large_ratio {p t r k : ℕ} (ht : 1 ≤ t) (large : 2 ^ 36 ≤ p)
    (hit : total (t : ℤ) = primes (p : ℤ)) (hr : r.Prime)
    (power : others (p : ℤ) = (r : ℤ) ^ k) : r = 3 ∧ p = 5 * t + 2 := by
  have lower : 1000 ≤ p := (by decide : 1000 ≤ (2 : ℕ) ^ 36).trans large
  rcases terminal_prime_power_index_trichotomy lower hit hr power with pair | eq | ⟨_, eq⟩
  · exact pair
  · exact (no_linear_ratio_two_large ht large hit eq).elim
  · have other : 2 ^ 22 ≤ p := (by decide : (2 : ℕ) ^ 22 ≤ 2 ^ 36).trans large
    exact (no_linear_ratio_five_halves_large ht other hit eq).elim

/-- The weighted estimate supplies the separation at the smaller explicit height. -/
theorem nonprime_prefix_not_isPrimePow_weighted {p t : ℕ} (ht : 1 ≤ t)
    (large : 2 ^ 100 ≤ p) (hit : total (t : ℤ) = primes (p : ℤ)) :
    ¬IsPrimePow (others (p : ℤ)).toNat := by
  have low : 4 ≤ p := (by decide : 4 ≤ (2 : ℕ) ^ 100).trans large
  have sumBound : 50 * primes (p : ℤ) ≤ (p : ℤ) ^ 2 := prime_sum_le_square_over (c := 50) low large
  have bound : (25 : ℤ) * (t : ℤ) * (t + 1) ≤ (p : ℤ) ^ 2 := by
    nlinarith only [sumBound, twice_total t, hit]
  have separated : 5 * t + 3 ≤ p := by
    by_contra! small
    have le : (p : ℤ) ≤ 5 * (t : ℤ) + 2 := by omega
    have squares : (p : ℤ) ^ 2 ≤ (5 * (t : ℤ) + 2) ^ 2 := by
      simpa only [pow_two] using mul_le_mul le le (by positivity) (by positivity)
    have htInt : (1 : ℤ) ≤ (t : ℤ) := by exact_mod_cast ht
    nlinarith only [squares, bound, htInt]
  exact nonprime_prefix_not_isPrimePow ht separated hit

end OMA.S_mo_212985.TerminalPrimePower

#print axioms OMA.S_mo_212985.TerminalPrimePower.prime_sum_le_square_over
#print axioms OMA.S_mo_212985.TerminalPrimePower.no_linear_ratio_two_large
#print axioms OMA.S_mo_212985.TerminalPrimePower.no_linear_ratio_five_halves_large
#print axioms OMA.S_mo_212985.TerminalPrimePower.terminal_prime_power_large_ratio
#print axioms OMA.S_mo_212985.TerminalPrimePower.nonprime_prefix_not_isPrimePow_weighted
