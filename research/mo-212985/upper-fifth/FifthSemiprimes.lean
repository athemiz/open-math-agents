import FifthSemiNumeric

set_option maxRecDepth 160000
set_option maxHeartbeats 0

namespace OMA.S_mo_212985.FifthSemiprime

private theorem numeric : computed 1232 43197 = 54116685685761149 := by
  have running0 := span00
  have running1 : computed 1232 17616 = 43858876163592314 :=
    add (b := 9424) (by decide) (by decide) running0 span01 (by decide)
  have running2 : computed 1232 25808 = 49497767554061731 :=
    add (b := 17616) (by decide) (by decide) running1 span02 (by decide)
  have running3 : computed 1232 34000 = 52815543860375318 :=
    add (b := 25808) (by decide) (by decide) running2 span03 (by decide)
  have running4 : computed 1232 42192 = 54099064174295677 :=
    add (b := 34000) (by decide) (by decide) running3 span04 (by decide)
  have running5 : computed 1232 43197 = 54116685685761149 :=
    add (b := 42192) (by decide) (by decide) running4 span05 (by decide)
  exact running5

theorem corrected : FourthMeissel.semiprimeSum 1865955979 1231 = 54116685685761149 := computed_sound.symm.trans numeric

#print axioms corrected

end OMA.S_mo_212985.FifthSemiprime
