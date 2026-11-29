import FourthSemiprimePart1
import FourthSemiprimePart2
import FourthSemiprimePart3
import FourthSemiprimePart4

namespace OMA.S_mo_212985.FourthMeissel

private theorem numeric : computed 1104 36652 = 28397779524081127 := by
  have p9808 := FourthSemiprimePart1.checked
  have p18768 : computed 1104 18768 = 24755403589953421 :=
    computed_join (b := 9808) (by decide) (by decide) p9808 FourthSemiprimePart2.checked (by decide)
  have p27728 : computed 1104 27728 = 27470404895391983 :=
    computed_join (b := 18768) (by decide) (by decide) p18768 FourthSemiprimePart3.checked (by decide)
  have p36652 : computed 1104 36652 = 28397779524081127 :=
    computed_join (b := 27728) (by decide) (by decide) p27728 FourthSemiprimePart4.checked (by decide)
  exact p36652

theorem semiprimes_target : semiprimeSum 1343338849 1103 = 28397779524081127 :=
  computed_sound.symm.trans numeric

#print axioms semiprimes_target

end OMA.S_mo_212985.FourthMeissel
