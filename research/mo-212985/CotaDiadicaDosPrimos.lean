import CotaPonderadaDosPrimos

namespace OMA.S_mo_212985.TerminalPrimePower

open Chebyshev Progress

/-- The product of the primes newly appearing in (k, 2k] divides a central binomial coefficient. -/
private theorem theta_double (k : ℕ) :
    theta ((2*k : ℕ) : ℝ) ≤ theta (k : ℝ) + (2*k : ℕ) * Real.log 2 := by
  have bound : primorial (2*k) ≤ primorial k * 2^(2*k) := by
    rw [two_mul]
    exact (primorial_add_le (m := k) (n := k) le_rfl).trans
      (Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _))
  have realBound : (primorial (2*k) : ℝ) ≤ (primorial k : ℝ) * 2^(2*k) := by
    exact_mod_cast bound
  have hlog := Real.log_le_log (by exact_mod_cast primorial_pos (2*k)) realBound
  rw [Real.log_mul (by exact_mod_cast primorial_ne_zero k) (by positivity), Real.log_pow] at hlog
  simpa only [theta_eq_log_primorial, Nat.floor_natCast] using hlog

/-- A bound for the weights of just the primes in (k, 2k]. -/
theorem dyadic_prime_sum_step {k m : ℕ} (large : 2^m ≤ k) :
    (m : ℤ) * (primes ((2*k : ℕ) : ℤ) - primes (k : ℤ)) ≤ ((2*k : ℕ) : ℤ)^2 := by
  let band := Nat.primesLE (2*k) \ Nat.primesLE k
  have subset : Nat.primesLE k ⊆ Nat.primesLE (2*k) := Nat.primesLE_mono (by omega)
  have split (f : ℕ → ℝ) :
      ∑ q ∈ band, f q = ∑ q ∈ Nat.primesLE (2*k), f q - ∑ q ∈ Nat.primesLE k, f q := by
    exact eq_sub_of_add_eq (Finset.sum_sdiff subset)
  have logStep : ∑ q ∈ band, Real.log (q : ℝ) ≤ (2*k : ℕ) * Real.log 2 := by
    rw [split, ← theta_eq_sum_primesLE_log, ← theta_eq_sum_primesLE_log]
    linarith only [theta_double k]
  have hp : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have weighted : ((m : ℝ) * Real.log 2) * ∑ q ∈ band, (q : ℝ) ≤
      ((2*k : ℕ) : ℝ) * ∑ q ∈ band, Real.log (q : ℝ) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro q hq
    obtain ⟨mem, absent⟩ := Finset.mem_sdiff.mp hq
    obtain ⟨qle, prime⟩ := Nat.mem_primesLE.mp mem
    have lower : k < q := by
      by_contra! h
      exact absent (Nat.mem_primesLE.mpr ⟨h,prime⟩)
    have logq : (m : ℝ) * Real.log 2 ≤ Real.log (q : ℝ) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) (by exact_mod_cast large.trans lower.le)
    calc _ ≤ Real.log (q : ℝ) * q := mul_le_mul_of_nonneg_right logq (by positivity)
         _ ≤ Real.log (q : ℝ) * ((2*k : ℕ) : ℝ) :=
           mul_le_mul_of_nonneg_left (by exact_mod_cast qle) (Real.log_natCast_nonneg q)
         _ = _ := mul_comm _ _
  have both := weighted.trans (mul_le_mul_of_nonneg_left logStep (by positivity))
  have result : (m : ℝ) * ∑ q ∈ band, (q : ℝ) ≤ ((2*k : ℕ) : ℝ)^2 := by
    apply (mul_le_mul_iff_of_pos_right hp).mp
    convert both using 1 <;> ring
  rw [split] at result
  rw [primes_eq_sum_primesLE, primes_eq_sum_primesLE]
  apply (Int.cast_le (R := ℝ)).mp
  push_cast
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using result

/-- Two dyadic intervals and a Chebyshev bound for the earlier primes. -/
theorem prime_sum_bound_seventy_two {p : ℕ} (large : 2^72 ≤ p) :
    50 * primes (p : ℤ) ≤ (p : ℤ)^2 := by
  let k := (p+3)/4
  have kBig : 2^70 ≤ k := by dsimp [k]; omega
  have k2 : 2^71 ≤ 2*k := by omega
  have l4 : 4 ≤ k := by omega
  have first := dyadic_prime_sum_step kBig
  have second := dyadic_prime_sum_step k2
  have bottom := prime_sum_le_square_over (c := 35) l4 kBig
  have up : p ≤ 2*(2*k) := by dsimp [k]; omega
  have down : 2*(2*k) ≤ p+3 := by dsimp [k]; omega
  have mono : primes (p : ℤ) ≤ primes ((2*(2*k) : ℕ) : ℤ) := by
    rw [primes_eq_sum_primesLE, primes_eq_sum_primesLE]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Nat.primesLE_mono up) (by intros; positivity)
  push_cast at first second bottom mono
  have intermediate : 51 * primes (2*(2*(k:ℤ))) ≤ (2*(2*(k:ℤ)))^2 := by
    nlinarith only [first,second,bottom,sq_nonneg (k : ℤ)]
  have kd : 2*(2*(k:ℤ)) ≤ (p:ℤ)+3 := by exact_mod_cast down
  have sqBound : (2*(2*(k:ℤ)))^2 ≤ ((p:ℤ)+3)^2 :=
    pow_le_pow_left₀ (by positivity) kd 2
  have pBig : (1000 : ℤ) ≤ p := by exact_mod_cast (show 1000 ≤ p by omega)
  have pos := mul_nonneg (sub_nonneg.mpr pBig) (show (0:ℤ) ≤ p by positivity)
  nlinarith only [mono, intermediate, sqBound, pos, pBig]

/-- At this height a triangular prime prefix has no prime-power complement. -/
theorem nonprime_prefix_not_isPrimePow_dyadic {p t : ℕ} (ht : 1 ≤ t)
    (large : 2 ^ 72 ≤ p) (hit : total (t : ℤ) = primes (p : ℤ)) :
    ¬IsPrimePow (others (p : ℤ)).toNat := by
  have sumBound := prime_sum_bound_seventy_two large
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

#print axioms OMA.S_mo_212985.TerminalPrimePower.prime_sum_bound_seventy_two
#print axioms OMA.S_mo_212985.TerminalPrimePower.nonprime_prefix_not_isPrimePow_dyadic
