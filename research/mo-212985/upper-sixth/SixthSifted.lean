import SixthRoughNumeric

set_option maxRecDepth 160000
set_option maxHeartbeats 0

namespace OMA.S_mo_212985.SixthRough

open RoughRecursion FifthRough

theorem sifted : LegendreSieve.S 2983842709 1440 = 345198871058718268 := by
  have s0 : q0 2983842709 = 1017521979628565447 := by fourth_kernel_rfl
  have s1 := part00 s0
  have s2 := part01 s1
  have s3 := part02 s2
  have s4 := part03 s3
  have s5 := part04 s4
  have s6 := part05 s5
  have s7 := part06 s6
  have s8 := part07 s7
  have model := sifted_eq 2983842709 1432
  rw [SixthRough.levels_ok] at model
  exact model.symm.trans ((sound224 2983842709).symm.trans s8)

#print axioms sifted

end OMA.S_mo_212985.SixthRough
