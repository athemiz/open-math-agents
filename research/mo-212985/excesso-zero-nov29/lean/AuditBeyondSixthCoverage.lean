import BeyondSixthCoverage

namespace OMA.S_mo_212985.LowerFactors.Range.AfterSixthExtension

open Progress

theorem certified_exact_bound :
    (integerSums ∩ nonprimeSums ∩ primeSums) ∩ Set.Iic (210306231930189769 : ℤ) = {28} :=
  singleton_through_extension

theorem certified_milestone :
    (integerSums ∩ nonprimeSums ∩ primeSums) ∩ Set.Iic (210000000000000000 : ℤ) = {28} := by
  ext x
  constructor
  · rintro ⟨hit, lower_bound⟩
    change x ≤ (210000000000000000 : ℤ) at lower_bound
    have ordering : (210000000000000000 : ℤ) ≤ 210306231930189769 := by decide
    have hx : x ∈ (integerSums ∩ nonprimeSums ∩ primeSums) ∩ Set.Iic (210306231930189769 : ℤ) :=
      ⟨hit, le_trans lower_bound ordering⟩
    rwa [certified_exact_bound] at hx
  · intro hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact ⟨witness, by decide⟩

#print axioms certified_exact_bound
#print axioms certified_milestone

end OMA.S_mo_212985.LowerFactors.Range.AfterSixthExtension
