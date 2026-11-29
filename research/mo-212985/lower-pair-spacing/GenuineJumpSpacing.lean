import GenuinePairSpacing
import PrimeJumpAtLowerPair

namespace OMA.S_mo_212985.LowerPairSpacing

open Progress Real

private theorem log_size {b : ℕ} (large : 400000000 ≤ b) :
    9 * (log (b : ℝ))^2 ≤ b := by
  have big : (400000000 : ℝ) ≤ b := by exact_mod_cast large
  obtain ⟨lo, hi⟩ := LogPrimeMass.log_bounds big
  have squared := mul_self_le_mul_self (by linarith : 0 ≤ log (b : ℝ)) hi
  have b0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  nlinarith only [squared, sq_sqrt b0, b0]

/-- Separation in the original lower sequences, allowing the lower prime mass to vary. -/
theorem value_gap_between_lower_pairs {t b t' b' : ℕ} (large : 400000000 ≤ b)
    (first : total (t : ℤ) = others (b : ℤ)) (second : total (t' : ℤ) = others (b' : ℤ))
    (rising : total (t : ℤ) < total (t' : ℤ)) :
    ⌊(3 / 5 : ℝ) * b * log b⌋ ≤ total (t' : ℤ) - total (t : ℤ) := by
  obtain ⟨order, Lpos, _, root, hsmall⟩ := genuine_lower_scales large first
  exact GenuinePairSpacing.gap_of_scaled_bounds (by omega) order first second rising Lpos
    (log_size large) root hsmall (Int.floor_le _)

/-- A prime jump containing a genuine lower coincidence cannot contain a larger one. -/
theorem no_larger_lower_pair_in_jump {t b t' b' p : ℕ} (large : 400000000 ≤ b)
    (first : total (t : ℤ) = others (b : ℤ)) (second : total (t' : ℤ) = others (b' : ℤ))
    (cross : primes (p : ℤ) - p < total (t : ℤ)) (beforeTop : total (t' : ℤ) ≤ primes (p : ℤ)) :
    total (t' : ℤ) ≤ total (t : ℤ) := by
  by_contra! rising
  obtain ⟨order, Lpos, _, root, hsmall, psmall⟩ := genuine_scales large first cross
  have far := GenuinePairSpacing.gap_of_scaled_bounds (p := (p : ℤ)) (by omega) order first second
    rising Lpos (log_size large) root hsmall (by exact_mod_cast psmall.le)
  omega

/-- Two lower pairs above the cutoff and lying in the same prime jump have the same value. -/
theorem at_most_one_lower_pair_in_jump {t b t' b' p : ℕ}
    (large : 400000000 ≤ b) (large' : 400000000 ≤ b')
    (first : total (t : ℤ) = others (b : ℤ)) (second : total (t' : ℤ) = others (b' : ℤ))
    (low : primes (p : ℤ) - p < total (t : ℤ)) (hi : total (t : ℤ) ≤ primes (p : ℤ))
    (low' : primes (p : ℤ) - p < total (t' : ℤ)) (hi' : total (t' : ℤ) ≤ primes (p : ℤ)) :
    total (t : ℤ) = total (t' : ℤ) :=
  le_antisymm (no_larger_lower_pair_in_jump large' second first low' hi)
    (no_larger_lower_pair_in_jump large first second low hi')

#print axioms value_gap_between_lower_pairs
#print axioms at_most_one_lower_pair_in_jump

end OMA.S_mo_212985.LowerPairSpacing
