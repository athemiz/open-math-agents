import CertificadoAntesDoQuinto
import FifthUpper

namespace OMA.S_mo_212985.LowerFactors.Range.FifthBoundary

theorem singleton_through_fifth :
    (integerSums ∩ nonprimeSums ∩ primeSums) ∩ Set.Iic (83556903507072345 : ℤ) = {28} :=
  singleton_past_fifth_of_skip singleton_before_fifth AfterFifth.fifth_skipped

#print axioms singleton_through_fifth

end OMA.S_mo_212985.LowerFactors.Range.FifthBoundary
