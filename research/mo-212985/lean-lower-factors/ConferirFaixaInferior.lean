import CertificadoInferiorQuarentaMilhoes

namespace OMA.S_mo_212985

example : Progress.others (41577291:ℤ) = Progress.total (40338012:ℤ) :=
  LowerFactors.Range.next_endpoint.1.trans LowerFactors.Range.next_endpoint.2.symm

example : (integerSums ∩ nonprimeSums ∩ primeSums) ∩ Set.Iic (813577626225077:ℤ) = {28} :=
  LowerFactors.Range.certified_interval

#print axioms LowerFactors.Range.certified_interval

end OMA.S_mo_212985
