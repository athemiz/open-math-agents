import ExtendAcrossSixth
import BlockWindow

namespace OMA.S_mo_212985.LowerFactors.Range.SixthBoundary

open Progress LowerBlockKernel

/-- Transfer the independent block certificate to the original three sets. -/
theorem extend_across_aggregate_block
    (previous : (integerSums ∩ nonprimeSums ∩ primeSums) ∩ Set.Iic (208973311797279654 : ℤ) = {28}) :
    (integerSums ∩ nonprimeSums ∩ primeSums) ∩ Set.Iic (208981195057696006 : ℤ) = {28} := by
  apply FifthBoundary.extend_over_clear_cutoffs previous
    (by decide) (by decide) _ _ aggregate_scan
  · change others (663438922 : ℤ) ≤ 208973311797279654
    have p := pilot_start.known
    have t := twice_total 663438922
    have c := partition (663438922 : ℤ)
    norm_num at p t
    omega
  · have monotone := nonprimePrefixMonotone (show (663471690 : ℤ) ≤ 663471690 + 1 by decide)
    have p := aggregate_scan.known
    have t := twice_total 663471690
    have c := partition (663471690 : ℤ)
    norm_num at p t
    change 208981195057696006 < others ((663471690 : ℤ) + 1)
    omega

#print axioms extend_across_aggregate_block

end OMA.S_mo_212985.LowerFactors.Range.SixthBoundary
