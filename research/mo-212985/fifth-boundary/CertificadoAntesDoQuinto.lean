import ExtensaoAteQuinto
import LimiteInferiorQuintoEncontro

namespace OMA.S_mo_212985.LowerFactors.Range.FifthBoundary

theorem singleton_before_fifth :
    (integerSums ∩ nonprimeSums ∩ primeSums) ∩ Set.Iic (83556903098276789 : ℤ) = {28} :=
  singleton_before_fifth_of_state Fifth.checked_before_fifth Fifth.fifth_lower_eq

#print axioms singleton_before_fifth

end OMA.S_mo_212985.LowerFactors.Range.FifthBoundary
