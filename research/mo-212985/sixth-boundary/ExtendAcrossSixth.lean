import SingletonAtPrimeWindows
import LowerSixthEndpoint

namespace OMA.S_mo_212985.LowerFactors.Range.SixthBoundary

open Progress PrimePrefixWindows

/-- A lower-cutoff certificate suffices to join the two fifth/sixth prime windows. -/
theorem continuous_through_sixth_of_state
    (clear : State 419791181 663430729 11114822740984434) :
    (integerSums ∩ nonprimeSums ∩ primeSums) ∩ Set.Iic (208973311797279654 : ℤ) = {28} := by
  have bridge : (integerSums ∩ nonprimeSums ∩ primeSums) ∩
      Set.Iic (208955344344897380 : ℤ) = {28} := by
    apply FifthBoundary.extend_over_clear_cutoffs singleton_through_fifth_prime_window
      (by decide) (by decide) _ _ clear
    · change others (419791181 : ℤ) ≤ 83568312562891379
      rw [Fifth.fifth_lower_eq]
      have h := twice_total 408795555
      norm_num at h
      omega
    · change 208955344344897380 < others (663430730 : ℤ)
      rw [LowerSixthEndpoint.lower_value]
      decide
  exact extend_singleton bridge (by decide) (by decide) sixth_padded

#print axioms continuous_through_sixth_of_state

end OMA.S_mo_212985.LowerFactors.Range.SixthBoundary
