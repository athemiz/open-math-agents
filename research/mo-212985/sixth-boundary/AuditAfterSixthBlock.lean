import AfterSixthBlock
import ContinuousSixth

namespace OMA.S_mo_212985.LowerFactors.Range.SixthBoundary

theorem singleton_after_sixth_block :
    (integerSums ∩ nonprimeSums ∩ primeSums) ∩ Set.Iic (208981195057696006 : ℤ) = {28} :=
  extend_across_aggregate_block singleton_through_sixth_prime_window

example {x : ℤ} (hit : x ∈ integerSums ∩ nonprimeSums ∩ primeSums)
    (bound : x ≤ 208981195057696006) : x = 28 := by
  have hx : x ∈ (integerSums ∩ nonprimeSums ∩ primeSums) ∩ Set.Iic (208981195057696006 : ℤ) :=
    ⟨hit, bound⟩
  rwa [singleton_after_sixth_block, Set.mem_singleton_iff] at hx

#print axioms singleton_after_sixth_block

end OMA.S_mo_212985.LowerFactors.Range.SixthBoundary
