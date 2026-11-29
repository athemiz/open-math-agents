import SixthSemiNumeric

set_option maxRecDepth 160000
set_option maxHeartbeats 0

namespace OMA.S_mo_212985.SixthSemiprime


private theorem numeric : computed 1440 54625 = 136243525724657622 := by
  have s0 := part00
  have s1 : computed 1440 17824 = 102508939718690500 :=
    add (b := 9632) (by decide) (by decide) s0 part01 (by decide)
  have s2 : computed 1440 26016 = 116895834365636480 :=
    add (b := 17824) (by decide) (by decide) s1 part02 (by decide)
  have s3 : computed 1440 34208 = 126480501755315610 :=
    add (b := 26016) (by decide) (by decide) s2 part03 (by decide)
  have s4 : computed 1440 42400 = 132717012645171729 :=
    add (b := 34208) (by decide) (by decide) s3 part04 (by decide)
  have s5 : computed 1440 50592 = 135846075884463776 :=
    add (b := 42400) (by decide) (by decide) s4 part05 (by decide)
  have s6 : computed 1440 54625 = 136243525724657622 :=
    add (b := 50592) (by decide) (by decide) s5 part06 (by decide)
  exact s6

theorem corrected : FourthMeissel.semiprimeSum 2983842709 1439 = 136243525724657622 := computed_sound.symm.trans numeric

#print axioms corrected

end OMA.S_mo_212985.SixthSemiprime
