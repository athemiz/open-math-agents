import AuditAfterSixthBlock
import BeyondSixthPart001
import BeyondSixthPart002

namespace OMA.S_mo_212985.LowerFactors.Range.AfterSixthExtension

open Progress LowerBlockKernel

theorem checked_extension : State 663438922 665568842 11184710123205133 := by
  have h := aggregate_scan
  have h := part001 h
  have h := part002 h
  exact h

theorem singleton_through_extension :
    (integerSums ∩ nonprimeSums ∩ primeSums) ∩ Set.Iic (210306231930189769 : ℤ) = {28} := by
  apply FifthBoundary.extend_over_clear_cutoffs SixthBoundary.singleton_after_sixth_block
    (by decide) (by decide) _ _ checked_extension
  · change others (663438922 : ℤ) ≤ 208981195057696006
    have p := pilot_start.known
    have t := twice_total 663438922
    have c := partition (663438922 : ℤ)
    norm_num at p t
    omega
  · have mono := nonprimePrefixMonotone (show (665568842 : ℤ) ≤ 665568842 + 1 by decide)
    have p := checked_extension.known
    have t := twice_total 665568842
    have c := partition (665568842 : ℤ)
    norm_num at p t
    change 210306231930189769 < others ((665568842 : ℤ) + 1)
    omega

#print axioms checked_extension
#print axioms singleton_through_extension

end OMA.S_mo_212985.LowerFactors.Range.AfterSixthExtension
