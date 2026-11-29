import NiveisDoQuarto00
import NiveisDoQuarto01
import NiveisDoQuarto02
import NiveisDoQuarto03
import NiveisDoQuarto04
import NiveisDoQuarto05
import NiveisDoQuarto06
import NiveisDoQuarto07
import NiveisDoQuarto08

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace OMA.S_mo_212985.FourthRough

theorem levels_eq : levels = RoughRecursion.descending 1096 := by
  have h0 : RoughRecursion.descending 0 = list0 := rfl
  have h128 := from0 h0
  have h256 := from128 h128
  have h384 := from256 h256
  have h512 := from384 h384
  have h640 := from512 h512
  have h768 := from640 h640
  have h896 := from768 h768
  have h1024 := from896 h896
  have h1096 := from1024 h1024
  exact h1096.symm

#print axioms levels_eq

end OMA.S_mo_212985.FourthRough
