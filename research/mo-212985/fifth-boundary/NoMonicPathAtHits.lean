import DistinguishQuarticsAtHits
import MonicPathsAndDenominators

namespace OMA.S_mo_212985.DiscriminantSupport

open Progress PrimeSumGrowth

/-- Excludes a chain of bidirectional monic modular relations, even through
elements of an extension field. The two prime-sum bounds are external inputs. -/
theorem no_monic_path_at_hits (K : Type*) [Field K] [Algebra ℚ K] {p q t b s c : ℕ}
    (lowerBound : ∀ n : ℕ, 400000000 ≤ n → lower (n : ℝ) ≤ (primes (n : ℤ) : ℝ))
    (upperBound : ∀ n : ℕ, 400000000 ≤ n → (primes (n : ℤ) : ℝ) ≤ upper (n : ℝ))
    (order : p < q) (hb : ¬ b.Prime) (hp : p.Prime) (hc : ¬ c.Prime) (hq : q.Prime)
    (oldLower : total (t : ℤ) = others (b : ℤ))
    (oldUpper : total (t : ℤ) = primes (p : ℤ))
    (newLower : total (s : ℤ) = others (c : ℤ))
    (newUpper : total (s : ℤ) = primes (q : ℤ)) :
    ¬ MonicPath (algebraMap ℚ K (cutJ p t b)) (algebraMap ℚ K (cutJ q s c)) := by
  intro path
  exact distinct_denominator_primes_at_hits lowerBound upperBound order hb hp hc hq
    oldLower oldUpper newLower newUpper (denominator_primes_eq_of_monic_path path)

#print axioms no_monic_path_at_hits

end OMA.S_mo_212985.DiscriminantSupport
