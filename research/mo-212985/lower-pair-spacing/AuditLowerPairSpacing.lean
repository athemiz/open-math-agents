import GenuineJumpSpacing
import LowerPairReduction
import SixthUpperTriangles

open OMA.S_mo_212985 OMA.S_mo_212985.Progress OMA.S_mo_212985.LowerPairSpacing

example {b t p : ℕ} (hb : 400000000 ≤ b) (eq : total (t : ℤ) = others (b : ℤ))
    (prior : primes (p : ℤ) - p < total (t : ℤ)) (skipped : total (t : ℤ) < primes (p : ℤ)) :
    ¬ ∃ a c : ℕ, total (a : ℤ) = primes (p : ℤ) ∧
      total (c : ℤ) = primes (p : ℤ) + primes (b : ℤ) := by
  intro both
  exact skipped.ne ((two_triangles_at_top_iff hb eq prior skipped.le).mp both).symm

example {b t b' t' p : ℕ} (hb : 400000000 ≤ b)
    (first : total (t : ℤ) = others (b : ℤ)) (second : total (t' : ℤ) = others (b' : ℤ))
    (prior : primes (p : ℤ) - p < total (t : ℤ)) (larger : total (t : ℤ) < total (t' : ℤ)) :
    primes (p : ℤ) < total (t' : ℤ) := by
  by_contra! small
  exact larger.not_ge (no_larger_lower_pair_in_jump hb first second prior small)

#print axioms LogPrimeMass.upper
#print axioms LogPrimeMass.lower
#print axioms LowerPairSpacing.downward_separation
#print axioms LowerPairSpacing.upward_separation
#print axioms two_triangles_at_top_iff
#print axioms value_gap_between_lower_pairs
#print axioms at_most_one_lower_pair_in_jump
#print axioms original_iff_excludes_upper_triangles
#print axioms sixth_upper_not_triangular
#print axioms sixth_shifted_upper_not_triangular
