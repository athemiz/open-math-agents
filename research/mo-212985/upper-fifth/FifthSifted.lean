import FifthRoughNumeric

set_option maxRecDepth 160000
set_option maxHeartbeats 0

namespace OMA.S_mo_212985.FifthRough

open RoughRecursion

theorem sifted : LegendreSieve.S 1865955979 1232 = 137673589067133674 := by
  have s0 : q0 1865955979 = 397919053634029768 := by fourth_kernel_rfl
  have s1 := part00 s0
  have s2 := part01 s1
  have s3 := part02 s2
  have s4 := part03 s3
  have s5 := part04 s4
  have s6 := part05 s5
  have s7 := part06 s6
  have s8 := part07 s7
  have s9 := part08 s8
  have model := sifted_eq 1865955979 1224
  rw [levels_ok] at model
  exact model.symm.trans ((sound198 1865955979).symm.trans s9)

#print axioms sifted

end OMA.S_mo_212985.FifthRough
