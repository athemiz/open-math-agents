import PrimeJumpAtLowerPair
import LowerSixthEndpoint
import SixthUpper

namespace OMA.S_mo_212985.LowerPairSpacing

open Progress LowerFactors.Range

/-- A single nonresidue of the triangular discriminant rules out every triangular index. -/
theorem no_triangle_of_residue (q : ℕ) [NeZero q] {s : ℤ}
    (exclude : ∀ z : ZMod q, z^2 ≠ 8*(s : ZMod q)+1) (a : ℕ) : total (a : ℤ) ≠ s := by
  intro eq
  have sq : (2*(a : ℤ)+1)^2 = 8*s+1 := by nlinarith only [twice_total a, eq]
  have modEq := congrArg (fun z : ℤ => (z : ZMod q)) sq
  push_cast at modEq
  exact exclude _ modEq

theorem sixth_upper_not_triangular (a : ℕ) :
    total (a : ℤ) ≠ primes (2983842709 : ℤ) := by
  apply no_triangle_of_residue 11 _ a
  rw [AfterSixth.sixth_prime_sum]
  decide

theorem sixth_shifted_upper_not_triangular (c : ℕ) :
    total (c : ℤ) ≠ primes (2983842709 : ℤ) + primes (663430730 : ℤ) := by
  apply no_triangle_of_residue 7 _ c
  rw [AfterSixth.sixth_prime_sum, LowerSixthEndpoint.prime_sum]
  decide

#print axioms sixth_upper_not_triangular
#print axioms sixth_shifted_upper_not_triangular

end OMA.S_mo_212985.LowerPairSpacing
