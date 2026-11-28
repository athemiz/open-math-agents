import BaseDaProva

namespace OMA.S_mo_212985.LargeFactorCut

open Progress

/-- The integer residual is twice the difference between the line of slope
`d` and the prime prefix. The supplied sum may be a certified numeric value. -/
def residual (d n : ℕ) (primeSum : ℤ) : ℤ :=
  (d : ℤ) * (2 * (n : ℤ) - (d : ℤ) + 1) - 2 * primeSum

/-- The change at a single index lies between zero and the new summand. -/
theorem prime_increment_bounds (n : ℕ) :
    0 ≤ primes ((n+1 : ℕ) : ℤ) - primes (n : ℤ) ∧
      primes ((n+1 : ℕ) : ℤ) - primes (n : ℤ) ≤ (n : ℤ)+1 := by
  by_cases hzero : n = 0
  · subst n
    decide
  have interval :
      Finset.Icc (2 : ℤ) ((n : ℤ)+1) =
        insert ((n : ℤ)+1) (Finset.Icc 2 (n : ℤ)) := by
    ext z
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have fresh : ((n : ℤ)+1) ∉
      (Finset.Icc 2 (n : ℤ)).filter (fun z => z.toNat.Prime) := by
    simp
  simp only [Nat.cast_add, Nat.cast_one, primes, interval, Finset.filter_insert]
  split <;> (try simp only [Finset.sum_insert fresh]) <;> omega

/-- On indices below `d`, the residual increases strictly. -/
theorem residual_strictMonoOn (d : ℕ) :
    StrictMonoOn (fun n : ℕ => residual d n (primes (n : ℤ))) (Set.Iio d) := by
  apply strictMonoOn_of_lt_succ Set.ordConnected_Iio
  intro n _ _ inRange
  change (n+1 : ℕ) < d at inRange
  change residual d n (primes (n : ℤ)) <
    residual d (n+1) (primes ((n+1 : ℕ) : ℤ))
  have slope : (n : ℤ)+1 < (d : ℤ) := by exact_mod_cast inRange
  have increment := (prime_increment_bounds n).2
  unfold residual
  push_cast at increment ⊢
  nlinarith only [increment, slope]

/-- Two consecutive opposite signs rule out the factor equation at every
natural index below `d`. -/
theorem exclude_from_adjacent_signs {d b n : ℕ} {s₀ s₁ : ℤ}
    (hb : b < d) (hn : n+1 < d)
    (sum₀ : primes (n : ℤ) = s₀) (sum₁ : primes ((n+1 : ℕ) : ℤ) = s₁)
    (negative : residual d n s₀ < 0) (positive : 0 < residual d (n+1) s₁) :
    2 * primes (b : ℤ) ≠ (d : ℤ) * (2 * (b : ℤ) - (d : ℤ) + 1) := by
  intro equality
  have zero : residual d b (primes (b : ℤ)) = 0 := by
    unfold residual
    omega
  have mono := (residual_strictMonoOn d).monotoneOn
  have left : n ∈ Set.Iio d := Set.mem_Iio.mpr (by omega)
  by_cases h : b ≤ n
  · have order := mono (Set.mem_Iio.mpr hb) left h
    change residual d b (primes (b : ℤ)) ≤ residual d n (primes (n : ℤ)) at order
    rw [zero, sum₀] at order
    omega
  · have order := mono (Set.mem_Iio.mpr hn) (Set.mem_Iio.mpr hb) (show n+1 ≤ b by omega)
    change residual d (n+1) (primes ((n+1 : ℕ) : ℤ)) ≤
      residual d b (primes (b : ℤ)) at order
    rw [zero, sum₁] at order
    omega

/-- The large factor of the difference of triangular sums has the required
linear form in the nonprime cutoff. -/
theorem large_factor_equation (t b : ℕ) (same : total (t : ℤ) = others (b : ℤ)) :
    2 * primes (b : ℤ) = ((b+t+1 : ℕ) : ℤ) *
      (2 * (b : ℤ) - ((b+t+1 : ℕ) : ℤ) + 1) := by
  have decomposition := partition (b : ℤ)
  push_cast
  nlinarith only [decomposition, same, twice_total b, twice_total t]

/-- Numerically certified adjacent signs exclude a triangular nonprime sum
whose large factor is `b+t+1`. -/
theorem exclude_triangular_nonprime {d b t n : ℕ} {s₀ s₁ : ℤ}
    (largeFactor : d = b+t+1) (hn : n+1 < d)
    (sum₀ : primes (n : ℤ) = s₀) (sum₁ : primes ((n+1 : ℕ) : ℤ) = s₁)
    (negative : residual d n s₀ < 0) (positive : 0 < residual d (n+1) s₁) :
    total (t : ℤ) ≠ others (b : ℤ) := by
  intro same
  have contradiction := exclude_from_adjacent_signs (b := b) (by omega) hn
    sum₀ sum₁ negative positive
  apply contradiction
  rw [largeFactor]
  exact large_factor_equation t b same

end OMA.S_mo_212985.LargeFactorCut
