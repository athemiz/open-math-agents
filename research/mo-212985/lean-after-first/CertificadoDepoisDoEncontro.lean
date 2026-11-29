import ContinuarDepoisDoEncontro
import Aggregate234FirstBracket
import FaixaAposEncontroParte1
import FaixaAposEncontroParte2
import FaixaAposEncontroParte3
import FaixaAposEncontroParte4
import FaixaAposEncontroParte5
import FaixaAposEncontroParte6
import FaixaAposEncontroParte7
import FaixaAposEncontroParte8

namespace OMA.S_mo_212985.LowerFactors.Range.AfterFirst

open Progress

theorem checked_next : State 41577291 58350827 98016240145425 :=
  part8 (part7 (part6 (part5 (part4 (part3 (part2 (part1 startState)))))))

theorem skipped : (813577626225078:ℤ) ∉ primeSums :=
  first_skipped BitSieve.Certified.aggregate_first_bracket

theorem certified_interval :
    (integerSums ∩ nonprimeSums ∩ primeSums) ∩ Set.Iic (1604393353172780:ℤ) = {28} :=
  extend_past_first skipped checked_next

theorem following : others (58350828:ℤ)=1604393353172781 ∧
    total (56646153:ℤ)=1604393353172781 := next_lower checked_next

#print axioms checked_next
#print axioms skipped
#print axioms certified_interval
#print axioms following

end OMA.S_mo_212985.LowerFactors.Range.AfterFirst
