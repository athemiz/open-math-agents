import ParcelasDiretasDoQuarto00
import ParcelasDiretasDoQuarto01
import ParcelasDiretasDoQuarto02
import ParcelasDiretasDoQuarto03
import ParcelasDiretasDoQuarto04
import ParcelasDiretasDoQuarto05
import ParcelasDiretasDoQuarto06
import ParcelasDiretasDoQuarto07
import CorrecaoDosNiveisDiretos
import IndicesPrimosDoQuarto

namespace OMA.S_mo_212985.FourthRough
open FourthSpecialized RoughRecursion

theorem computed : RoughRecursion.eval oracle levels 1343338849 = 72398750852640833 := by
  have s0 : q0 fastWheel 1343338849 = 206235344676494008 := by rough_kernel_refl
  have s1 := section0 s0
  have s2 := section1 s1
  have s3 := section2 s2
  have s4 := section3 s3
  have s5 := section4 s4
  have s6 := section5 s5
  have s7 := section6 s6
  have s8 := section7 s7
  exact (sound181 fastWheel_eq 1343338849).symm.trans s8

#print axioms computed
end OMA.S_mo_212985.FourthRough
