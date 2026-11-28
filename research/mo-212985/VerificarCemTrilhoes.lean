import CertificadoCemTrilhoes

namespace OMA.S_mo_212985.BitSieve.Certified.HundredTrillion

open Progress

/-- The full three-set equality throughout the original author's search range. -/
theorem original_interval :
    (integerSums ∩ nonprimeSums ∩ primeSums) ∩ Set.Iic (100000000000000 : ℤ)
      = {28} := by
  ext x
  constructor
  · rintro ⟨mem, upper⟩
    exact Set.mem_singleton_iff.mpr (original_search_range x mem upper)
  · intro mem
    obtain rfl := Set.mem_singleton_iff.mp mem
    exact ⟨witness, by decide⟩

theorem certified_interval :
    (integerSums ∩ nonprimeSums ∩ primeSums) ∩ Set.Iic (103572246995362 : ℤ)
      = {28} := by
  ext x
  constructor
  · rintro ⟨mem, upper⟩
    exact Set.mem_singleton_iff.mpr (closed_range x mem upper)
  · intro mem
    obtain rfl := Set.mem_singleton_iff.mp mem
    exact ⟨witness, by decide⟩

end OMA.S_mo_212985.BitSieve.Certified.HundredTrillion

#print axioms OMA.S_mo_212985.BitSieve.Certified.HundredTrillion.original_interval
#print axioms OMA.S_mo_212985.BitSieve.Certified.HundredTrillion.certified_interval
