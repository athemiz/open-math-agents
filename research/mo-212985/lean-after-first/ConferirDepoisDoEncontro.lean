import CertificadoDepoisDoEncontro

namespace OMA.S_mo_212985

example : (813577626225078:ℤ) ∉ primeSums := LowerFactors.Range.AfterFirst.skipped

example : (integerSums ∩ nonprimeSums ∩ primeSums) ∩ Set.Iic (1604393353172780:ℤ) = {28} :=
  LowerFactors.Range.AfterFirst.certified_interval

#print axioms LowerFactors.Range.AfterFirst.certified_interval

end OMA.S_mo_212985
