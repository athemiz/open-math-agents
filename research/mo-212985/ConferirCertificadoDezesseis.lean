import CertificadoDezesseis

open OMA.S_mo_212985 OMA.S_mo_212985.BitSieve

example : Checked allowed 16777216 8729068693022 :=
  Certified.Sixteen.checked_endpoint

theorem unico_ate_dezesseis :
    (integerSums ∩ nonprimeSums ∩ primeSums) ∩ Set.Iic (8729068693022 : ℤ) = {28} := by
  ext x
  constructor
  · intro h
    exact Set.mem_singleton_iff.mpr (Certified.Sixteen.closed_range x h.1 h.2)
  · intro h
    rcases Set.mem_singleton_iff.mp h with rfl
    exact ⟨Progress.witness, by decide⟩

#print axioms unico_ate_dezesseis
