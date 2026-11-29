import Fronteira305Milhoes
import SaltoPrimoDoQuarto
import LimiteInferiorQuartoEncontro

namespace OMA.S_mo_212985.LowerFactors.Range.FourthBoundary

open Progress

theorem singleton_through_fourth :
    (integerSums ∩ nonprimeSums ∩ primeSums) ∩ Set.Iic (44067383554687502 : ℤ) = {28} :=
  extend_past_fourth Fourth.checked_before_fourth Fourth.checked_after_fourth fourth_skipped

#print axioms singleton_through_fourth

end OMA.S_mo_212985.LowerFactors.Range.FourthBoundary
