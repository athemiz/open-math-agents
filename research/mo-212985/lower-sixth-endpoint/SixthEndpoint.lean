import LowerSixthEndpoint
import SixthUpper

namespace OMA.S_mo_212985.LowerSixthEndpoint

open Progress

/-- The sixth candidate belongs to the triangular and nonprime-prefix sets,
and its value is strictly between successive prime prefixes. -/
theorem sixth_endpoint :
    (208955344344897381 : ℤ) ∈ integerSums ∩ nonprimeSums ∧
      (208955344344897381 : ℤ) ∉ primeSums := by
  refine ⟨?_, LowerFactors.Range.AfterSixth.sixth_skipped⟩
  refine ⟨⟨(646460121 : ℤ), ?_⟩, ⟨(663430730 : ℤ), ?_, ?_⟩⟩
  · change total (646460121 : ℤ) = 208955344344897381
    exact lower_eq.symm.trans lower_value
  · simpa using not_prime
  · change (208955344344897381 : ℤ) = others (663430730 : ℤ)
    exact lower_value.symm

#print axioms sixth_endpoint

end OMA.S_mo_212985.LowerSixthEndpoint
