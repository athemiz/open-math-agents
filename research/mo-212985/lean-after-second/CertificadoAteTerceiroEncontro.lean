import ContinuarAposSegundoEncontro
import Aggregate240CertifiedInterval
import FaixaAposSegundoParte1
import FaixaAposSegundoParte2
import FaixaAposSegundoParte3
import FaixaAposSegundoParte4
import FaixaAposSegundoParte5
import FaixaAposSegundoParte6
import FaixaAposSegundoParte7
import FaixaAposSegundoParte8
import FaixaAposSegundoParte9
import FaixaAposSegundoParte10
import FaixaAposSegundoParte11
import FaixaAposSegundoParte12
import FaixaAposSegundoParte13
import FaixaAposSegundoParte14

namespace OMA.S_mo_212985.LowerFactors.Range.AfterSecond

open Progress

theorem checked_to_third : State 58350828 87388599 214844792156995 :=
  (part14 (part13 (part12 (part11 (part10 (part9 (part8 (part7 (part6 (part5 (part4 (part3 (part2 (part1 third_start))))))))))))))

theorem third_lower : others (87388600:ℤ)=3603538956517305 ∧
    total (84894510:ℤ)=3603538956517305 := at_third_lower checked_to_third

theorem certified_to_third_lower :
    (integerSums ∩ nonprimeSums ∩ primeSums) ∩ Set.Iic (3603538956517304:ℤ) = {28} :=
  extend_missed_candidate (start:=58350828) (finish:=87388599) AfterFirst.certified_interval
    (by decide) (by decide) AfterFirst.following.1 second_skipped checked_to_third third_lower.1

#print axioms checked_to_third
#print axioms third_lower
#print axioms certified_to_third_lower

end OMA.S_mo_212985.LowerFactors.Range.AfterSecond
