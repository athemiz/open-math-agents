import MiddleLowerSpacing
import TinyLowerSpacing
import GenuineJumpSpacing
import RestoNoUltimoPrimo

namespace OMA.S_mo_212985.AllPrimeJumps

open Progress

/-- If a genuine lower pair lies strictly above the preceding prime sum, every
larger lower pair is strictly above the current prime sum. -/
theorem no_larger_pair {t b t' b' p : ℕ} (prime : p.Prime)
    (first : total (t : ℤ) = others (b : ℤ)) (second : total (t' : ℤ) = others (b' : ℤ))
    (low : primes (p : ℤ) - p < total (t : ℤ)) (rising : total (t : ℤ) < total (t' : ℤ)) :
    primes (p : ℤ) < total (t' : ℤ) := by
  by_contra! high
  by_cases small : b < 1000
  · exact TinyLowerSpacing.no_larger_lower_pair_in_jump small first prime low rising high second
  by_cases big : 400000000 ≤ b
  · exact rising.not_ge (LowerPairSpacing.no_larger_lower_pair_in_jump big first second low high)
  exact rising.not_ge (MiddleLowerSpacing.no_second (by omega) (by omega) prime first second low high)

/-- Every genuine prime jump contains at most one positive value that is both a
triangular sum and a nonprime prefix, over all cutoffs. -/
theorem at_most_one {t b t' b' p : ℕ} (prime : p.Prime)
    (first : total (t : ℤ) = others (b : ℤ)) (second : total (t' : ℤ) = others (b' : ℤ))
    (lo : primes (p : ℤ) - p < total (t : ℤ)) (hi : total (t : ℤ) ≤ primes (p : ℤ))
    (lo' : primes (p : ℤ) - p < total (t' : ℤ)) (hi' : total (t' : ℤ) ≤ primes (p : ℤ)) :
    total (t : ℤ) = total (t' : ℤ) := by
  rcases lt_trichotomy (total (t : ℤ)) (total (t' : ℤ)) with less | eq | more
  · exact False.elim (hi'.not_gt (no_larger_pair prime first second lo less))
  · exact eq
  · exact False.elim (hi.not_gt (no_larger_pair prime second first lo' more))

#print axioms at_most_one

private theorem lower_cutoffs {x : ℤ} (positive : 0 < x)
    (h : x ∈ integerSums ∩ nonprimeSums) :
    ∃ t b : ℕ, total (t : ℤ) = x ∧ others (b : ℤ) = x := by
  obtain ⟨⟨t, ht⟩, b, _, hb⟩ := h
  change total t = x at ht
  change x = others b at hb
  have t0 : 0 ≤ t := by
    by_contra! neg
    have null : total t = 0 := by simp [total, Finset.Icc_eq_empty_of_lt (by omega : t < 1)]
    omega
  have b0 : 0 ≤ b := by
    by_contra! neg
    have null : others b = 0 := by simp [others, Finset.Icc_eq_empty_of_lt (by omega : b < 1)]
    omega
  exact ⟨t.toNat, b.toNat, by rwa [Int.toNat_of_nonneg t0],
    by rw [Int.toNat_of_nonneg b0]; exact hb.symm⟩

/-- At every prime, the official integer and nonprime sum sets have at most
one value in the half-open jump ending at the prime sum. -/
theorem official_lower_values_subsingleton (p : ℕ) (prime : p.Prime) :
    ((integerSums ∩ nonprimeSums) ∩ Set.Ioc (primes (p : ℤ)-p) (primes (p : ℤ))).Subsingleton := by
  rintro x ⟨hx, lo, hi⟩ y ⟨hy, lo', hi'⟩
  have bound := TerminalRemainder.positive_prefix p prime
  obtain ⟨t,b,xt,xb⟩ := lower_cutoffs (by omega) hx
  obtain ⟨t',b',yt,yb⟩ := lower_cutoffs (by omega) hy
  exact xt.symm.trans ((at_most_one prime (xt.trans xb.symm) (yt.trans yb.symm)
    (by omega) (by omega) (by omega) (by omega)).trans yt)

#print axioms official_lower_values_subsingleton

end OMA.S_mo_212985.AllPrimeJumps
