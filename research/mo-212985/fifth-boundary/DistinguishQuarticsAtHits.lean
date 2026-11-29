import CertificadoAposQuinto
import QuarticSupportFromPrimeBounds
import DistinctQuarticDenominators

namespace OMA.S_mo_212985.DiscriminantSupport

open Progress PrimeSumGrowth QuarticSupport LowerFactors.Range

private theorem index_between {f : ℤ → ℤ} (mono : Monotone f)
    {value lo hi : ℤ} {n : ℕ} (atValue : f (n : ℤ) = value)
    (below : f lo < value) (above : value < f hi) :
    lo < (n : ℤ) ∧ (n : ℤ) < hi := by
  constructor
  · by_contra! wrong
    have comparison := mono wrong
    omega
  · by_contra! wrong
    have comparison := mono wrong
    omega

private theorem indices_at_28 {t b p : ℕ} (hp : p.Prime)
    (triangular : total (t : ℤ) = 28)
    (nonprimeSum : others (b : ℤ) = 28)
    (primeSum : primes (p : ℤ) = 28) :
    t = 7 ∧ b = 9 ∧ p = 11 := by
  have tRange := index_between total_mono (lo := 6) (hi := 8) triangular (by decide) (by decide)
  have bRange := index_between nonprimePrefixMonotone (lo := 8) (hi := 10)
    nonprimeSum (by decide) (by decide)
  have pRange := index_between primes_mono (lo := 10) (hi := 13) primeSum (by decide) (by decide)
  have notTwelve : p ≠ 12 := by
    rintro rfl
    exact (by decide : ¬ Nat.Prime 12) hp
  exact ⟨by omega, by omega, by omega⟩

private theorem indices_at_certified_hit {t b p : ℕ} (hb : ¬ b.Prime) (hp : p.Prime)
    (lowerHit : total (t : ℤ) = others (b : ℤ))
    (upperHit : total (t : ℤ) = primes (p : ℤ))
    (limit : total (t : ℤ) ≤ 83556903507072345) : t = 7 ∧ b = 9 ∧ p = 11 := by
  have hit : total (t : ℤ) ∈ integerSums ∩ nonprimeSums ∩ primeSums :=
    ⟨⟨⟨(t : ℤ), rfl⟩, ⟨(b : ℤ), by simpa using hb, lowerHit⟩⟩,
      ⟨(p : ℤ), by simpa using hp, upperHit⟩⟩
  have inside : total (t : ℤ) ∈
      (integerSums ∩ nonprimeSums ∩ primeSums) ∩ Set.Iic (83556903507072345 : ℤ) :=
    ⟨hit, limit⟩
  rw [FifthBoundary.singleton_through_fifth] at inside
  have value := Set.mem_singleton_iff.mp inside
  exact indices_at_28 hp value (lowerHit.symm.trans value) (upperHit.symm.trans value)

private theorem indices_at_small_hit {t b p : ℕ} (small : b < 400000000)
    (hb : ¬ b.Prime) (hp : p.Prime)
    (lowerHit : total (t : ℤ) = others (b : ℤ))
    (upperHit : total (t : ℤ) = primes (p : ℤ)) : t = 7 ∧ b = 9 ∧ p = 11 := by
  have nonnegative : 0 ≤ primes (b : ℤ) := by
    have comparison := primes_mono (show (0 : ℤ) ≤ b by positivity)
    rw [show primes (0 : ℤ) = 0 by decide] at comparison
    exact comparison
  have partitioned := partition (b : ℤ)
  have tBound : total (t : ℤ) ≤ total (b : ℤ) := by omega
  have bBound := total_mono (show (b : ℤ) ≤ 400000000 by exact_mod_cast small.le)
  have boundary : total (400000000 : ℤ) = 80000000200000000 := by
    have twice := twice_total 400000000
    norm_num at twice
    omega
  exact indices_at_certified_hit hb hp lowerHit upperHit (by omega)

private theorem large_indices {t b p : ℕ} (large : 400000000 ≤ b) (hp : p.Prime)
    (lowerHit : total (t : ℤ) = others (b : ℤ))
    (upperHit : total (t : ℤ) = primes (p : ℤ)) : 0 < t ∧ t < b := by
  have pSum := primes_mono (show (2 : ℤ) ≤ p by exact_mod_cast hp.two_le)
  have bSum := primes_mono (show (2 : ℤ) ≤ b by omega)
  rw [show primes (2 : ℤ) = 2 by decide] at pSum bSum
  constructor
  · by_contra! zero
    have tZero : t = 0 := by omega
    rw [tZero] at upperHit
    change total (0 : ℤ) = primes (p : ℤ) at upperHit
    rw [show total (0 : ℤ) = 0 by decide] at upperHit
    omega
  · by_contra! tooLarge
    have comparison := total_mono (show (b : ℤ) ≤ t by exact_mod_cast tooLarge)
    have partitioned := partition (b : ℤ)
    omega

/-- The sets of prime divisors of the reduced j-denominators distinguish
two genuine hits with increasing terminal primes. The only external
estimates are the stated lower and upper prime-sum envelopes. -/
theorem distinct_denominator_primes_at_hits {p q t b s c : ℕ}
    (lowerBound : ∀ n : ℕ, 400000000 ≤ n → lower (n : ℝ) ≤ (primes (n : ℤ) : ℝ))
    (upperBound : ∀ n : ℕ, 400000000 ≤ n → (primes (n : ℤ) : ℝ) ≤ upper (n : ℝ))
    (order : p < q) (hb : ¬ b.Prime) (hp : p.Prime) (hc : ¬ c.Prime) (hq : q.Prime)
    (oldLower : total (t : ℤ) = others (b : ℤ))
    (oldUpper : total (t : ℤ) = primes (p : ℤ))
    (newLower : total (s : ℤ) = others (c : ℤ))
    (newUpper : total (s : ℤ) = primes (q : ℤ)) :
    denominatorPrimes (cutJ p t b) ≠ denominatorPrimes (cutJ q s c) := by
  have cLarge : 400000000 ≤ c := by
    by_contra! small
    obtain ⟨_, _, qEq⟩ := indices_at_small_hit small hc hq newLower newUpper
    have primeOrder := primes_mono (show (p : ℤ) ≤ 11 by omega)
    have eleven : primes (11 : ℤ) = 28 := by decide
    obtain ⟨_, _, pEq⟩ := indices_at_certified_hit hb hp oldLower oldUpper (by omega)
    omega
  obtain ⟨cScale, _⟩ := quartic_support_from_prime_bounds lowerBound upperBound cLarge
    hq newLower newUpper
  obtain ⟨hs, hsc⟩ := large_indices cLarge hq newLower newUpper
  by_cases bLarge : 400000000 ≤ b
  · obtain ⟨bScale, bGrowth⟩ := quartic_support_from_prime_bounds lowerBound upperBound bLarge
      hp oldLower oldUpper
    obtain ⟨ht, htb⟩ := large_indices bLarge hp oldLower oldUpper
    exact distinct_denominator_primes hp hq order ht htb hs hsc bScale cScale newUpper.symm bGrowth
  · obtain ⟨tEq, bEq, pEq⟩ := indices_at_small_hit (lt_of_not_ge bLarge) hb hp oldLower oldUpper
    rw [tEq, bEq, pEq]
    intro same
    exact known_den_avoids_large_primes hq (by omega)
      (same.symm ▸ terminal_in_j_den hq hs hsc cScale)

#print axioms distinct_denominator_primes_at_hits

end OMA.S_mo_212985.DiscriminantSupport
