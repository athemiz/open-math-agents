import BaseDaProva
import PrimeSumGrowthAtOverlap
import Mathlib.Analysis.Complex.ExponentialBounds

namespace OMA.S_mo_212985.QuarticSupport

open Progress PrimeSumGrowth

private theorem log_bounds {x : ℝ} (large : 400000000 ≤ x) :
    19 ≤ Real.log x ∧ 100 * Real.log x ≤ x := by
  have positive : 0 < x := by linarith
  have expBound : Real.exp 1 ≤ (11 / 4 : ℝ) :=
    Real.exp_one_lt_d9.le.trans (by norm_num)
  have expThreshold : Real.exp 19 ≤ (400000000 : ℝ) := by
    calc
      Real.exp 19 = Real.exp 1 ^ 19 := by simp [← Real.exp_nat_mul]
      _ ≤ (11 / 4 : ℝ) ^ 19 := pow_le_pow_left₀ (Real.exp_nonneg _) expBound _
      _ ≤ 400000000 := by norm_num
  refine ⟨(Real.le_log_iff_exp_le positive).mpr (expThreshold.trans large), ?_⟩
  have logSplit : Real.log x = Real.log 200 + Real.log (x / 200) := by
    calc
      Real.log x = Real.log (200 * (x / 200)) := congrArg Real.log (by ring)
      _ = Real.log 200 + Real.log (x / 200) :=
        Real.log_mul (by norm_num) (by positivity)
  have first := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 200)
  have second := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < x / 200)
  linarith only [large, logSplit, first, second]

private theorem coarse_upper {x : ℝ} (logLower : 19 ≤ Real.log x) :
    upper x ≤ x ^ 2 / 36 := by
  have logPos : 0 < Real.log x := by linarith
  have reciprocal : 1 / Real.log x ≤ (1 : ℝ) / 19 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) logLower
  have mainTerm : x ^ 2 / (2 * Real.log x) ≤ x ^ 2 / (2 * 19) :=
    div_le_div_of_nonneg_left (sq_nonneg x) (by norm_num) (by linarith)
  calc
    upper x = x ^ 2 / (2 * Real.log x) * (1 + 1 / Real.log x) := rfl
    _ ≤ x ^ 2 / (2 * 19) * (1 + 1 / 19) :=
      mul_le_mul mainTerm (by linarith only [reciprocal]) (by positivity) (by positivity)
    _ ≤ x ^ 2 / 36 := by nlinarith only [sq_nonneg x]

private theorem prime_prefix_mono : Monotone primes := by
  intro left right ordered
  unfold primes
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n member
    obtain ⟨interval, prime⟩ := Finset.mem_filter.mp member
    obtain ⟨lower, upper⟩ := Finset.mem_Icc.mp interval
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨lower, upper.trans ordered⟩, prime⟩
  · intro n member _
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp member).1).1
    omega

private theorem last_prime_le_prefix {p : ℕ} (prime : p.Prime) :
    (p : ℤ) ≤ primes (p : ℤ) := by
  unfold primes
  apply Finset.single_le_sum (f := fun k : ℤ => k) (a := (p : ℤ))
  · intro n member
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp member).1).1
    omega
  · exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by exact_mod_cast prime.two_le, le_rfl⟩, by simpa using prime⟩

private theorem total_as_real (n : ℕ) :
    (total (n : ℤ) : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  have twice := congrArg (fun z : ℤ => (z : ℝ)) (twice_total n)
  push_cast at twice
  linarith only [twice]

/-- The external lower and upper prime-sum envelopes imply both support
inequalities at the actual integer cutoffs of a large overlap. -/
theorem quartic_support_from_prime_bounds {b p t : ℕ}
    (lowerBound : ∀ n : ℕ, 400000000 ≤ n → lower (n : ℝ) ≤ (primes (n : ℤ) : ℝ))
    (upperBound : ∀ n : ℕ, 400000000 ≤ n → (primes (n : ℤ) : ℝ) ≤ upper (n : ℝ))
    (large : 400000000 ≤ b) (hp : p.Prime)
    (lowerHit : total (t : ℤ) = others (b : ℤ))
    (upperHit : total (t : ℤ) = primes (p : ℤ)) :
    4 * b < p ∧ total ((b : ℤ) + 1) < primes ((p + t + 1 : ℕ) : ℤ) := by
  have largeReal : (400000000 : ℝ) ≤ b := by exact_mod_cast large
  obtain ⟨logLower, logUpper⟩ := log_bounds largeReal
  have sumEq : primes (b : ℤ) + primes (p : ℤ) = total (b : ℤ) := by
    rw [← upperHit, lowerHit]
    exact partition (b : ℤ)
  have sumReal := congrArg (fun z : ℤ => (z : ℝ)) sumEq
  push_cast at sumReal
  rw [total_as_real b] at sumReal
  have overlap : (primes (p : ℤ) : ℝ) =
      (b : ℝ) * ((b : ℝ) + 1) / 2 - (primes (b : ℤ) : ℝ) := by
    linarith only [sumReal]
  have scale : 4 * b < p := by
    by_contra! small
    have largeFour : 400000000 ≤ 4 * b := by omega
    have largeFourReal : (400000000 : ℝ) ≤ ((4 * b : ℕ) : ℝ) :=
      by exact_mod_cast largeFour
    have primeMonotone : (primes (p : ℤ) : ℝ) ≤ (primes ((4 * b : ℕ) : ℤ) : ℝ) := by
      exact_mod_cast (prime_prefix_mono (show (p : ℤ) ≤ ((4 * b : ℕ) : ℤ) by exact_mod_cast small))
    have lowerBudget := (upperBound b large).trans (coarse_upper logLower)
    have upperBudget := primeMonotone.trans
      ((upperBound (4 * b) largeFour).trans (coarse_upper (log_bounds largeFourReal).1))
    push_cast at upperBudget
    nlinarith only [overlap, lowerBudget, upperBudget, largeReal, sq_nonneg (b : ℝ)]
  have scaleReal : 4 * (b : ℝ) ≤ (p : ℝ) := by exact_mod_cast scale.le
  have pLarge : 400000000 ≤ p := by omega
  have endpointLarge : 400000000 ≤ p + t + 1 := by omega
  have primeTerm : (p : ℝ) ≤ (primes (p : ℤ) : ℝ) := by
    exact_mod_cast last_prime_le_prefix hp
  have lowerNonneg : 0 ≤ (primes (b : ℤ) : ℝ) := by
    exact (by unfold lower; positivity : 0 ≤ lower (b : ℝ)).trans (lowerBound b large)
  have yTri : (primes (p : ℤ) : ℝ) = (t : ℝ) * ((t : ℝ) + 1) / 2 := by
    rw [← upperHit, total_as_real]
  have triLower : ((t : ℝ) + 1 - 1) * ((t : ℝ) + 1) / 2 ≤
      (primes (p : ℤ) : ℝ) := by rw [add_sub_cancel_right, yTri]
  have triUpper : (primes (p : ℤ) : ℝ) < ((t : ℝ) + 1) * ((t : ℝ) + 1 + 1) / 2 := by
    nlinarith only [yTri, Nat.cast_nonneg (α := ℝ) t]
  have endpointBound : lower ((p : ℝ) + ((t : ℝ) + 1)) ≤
      (primes ((p + t + 1 : ℕ) : ℤ) : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using
      lowerBound (p + t + 1) endpointLarge
  have growth := prime_sum_growth_at_overlap logLower logUpper scaleReal primeTerm
    lowerNonneg overlap (by positivity) triLower triUpper
    (upperBound b large) (lowerBound p pLarge) (upperBound p pLarge) endpointBound
  refine ⟨scale, ?_⟩
  have endpoint := growth.2
  have endpointTri : (total ((b : ℤ) + 1) : ℝ) =
      ((b : ℝ) + 1) * ((b : ℝ) + 2) / 2 := by
    convert total_as_real (b + 1) using 1 <;> push_cast <;> ring
  rw [← endpointTri] at endpoint
  exact_mod_cast endpoint

#print axioms quartic_support_from_prime_bounds

end OMA.S_mo_212985.QuarticSupport
