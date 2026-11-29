import FourthComputeSemiprimes

namespace FourthSemiprimePart1

open OMA.S_mo_212985.FourthMeissel
open Lean Elab Tactic
set_option maxHeartbeats 0
set_option maxRecDepth 160000

local elab "kernel_rfl" : tactic => do
  let goal ← getMainGoal
  match ← goal.getType with
  | .app (.app (.app (.const ``Eq us) α) _) rhs =>
    goal.assign (mkApp2 (mkConst ``Eq.refl us) α rhs)
    replaceMainGoal []
  | _ => throwError "expected equality"

run_cmd do IO.println s!"semiprime part start {← IO.monoMsNow}"

private theorem c1360 : computed 1104 1360 = 1758322067072086 := by kernel_rfl

private theorem c1616 : computed 1360 1616 = 1743708403715800 := by kernel_rfl

private theorem c1872 : computed 1616 1872 = 1233144322418604 := by kernel_rfl

private theorem c2128 : computed 1872 2128 = 1155881487302522 := by kernel_rfl

private theorem c2384 : computed 2128 2384 = 1093506797806606 := by kernel_rfl

private theorem c2640 : computed 2384 2640 = 795670471028948 := by kernel_rfl

private theorem c2896 : computed 2640 2896 = 937134428495191 := by kernel_rfl

private theorem c3152 : computed 2896 3152 = 671167819743680 := by kernel_rfl

private theorem c3408 : computed 3152 3408 = 730771365234342 := by kernel_rfl

private theorem c3664 : computed 3408 3664 = 660707992760370 := by kernel_rfl

private theorem c3920 : computed 3664 3920 = 620936949105066 := by kernel_rfl

private theorem c4176 : computed 3920 4176 = 548473839144439 := by kernel_rfl

private theorem c4432 : computed 4176 4432 = 500829068041487 := by kernel_rfl

private theorem c4688 : computed 4432 4688 = 506704617890942 := by kernel_rfl

private theorem c4944 : computed 4688 4944 = 435541833188916 := by kernel_rfl

private theorem c5200 : computed 4944 5200 = 460692160091163 := by kernel_rfl

private theorem c5456 : computed 5200 5456 = 410505263164091 := by kernel_rfl

private theorem c5712 : computed 5456 5712 = 420566374235364 := by kernel_rfl

private theorem c5968 : computed 5712 5968 = 378622616849300 := by kernel_rfl

private theorem c6224 : computed 5968 6224 = 362898900127435 := by kernel_rfl

private theorem c6480 : computed 6224 6480 = 362701152668105 := by kernel_rfl

private theorem c6736 : computed 6480 6736 = 325291440495309 := by kernel_rfl

private theorem c6992 : computed 6736 6992 = 348050461103139 := by kernel_rfl

private theorem c7248 : computed 6992 7248 = 303912714580643 := by kernel_rfl

private theorem c7504 : computed 7248 7504 = 241291545051872 := by kernel_rfl

private theorem c7760 : computed 7504 7760 = 356223463532525 := by kernel_rfl

private theorem c8016 : computed 7760 8016 = 236536103867330 := by kernel_rfl

private theorem c8272 : computed 8016 8272 = 268396998281698 := by kernel_rfl

private theorem c8528 : computed 8272 8528 = 242708294469504 := by kernel_rfl

private theorem c8784 : computed 8528 8784 = 290334222091257 := by kernel_rfl

private theorem c9040 : computed 8784 9040 = 238479582182002 := by kernel_rfl

private theorem c9296 : computed 9040 9296 = 249124842231581 := by kernel_rfl

private theorem c9552 : computed 9296 9552 = 268162425548946 := by kernel_rfl

private theorem c9808 : computed 9552 9808 = 212255298356401 := by kernel_rfl

theorem checked : computed 1104 9808 = 19369255321876664 := by
  have p1360 := c1360
  have p1616 : computed 1104 1616 = 3502030470787886 :=
    computed_join (b := 1360) (by decide) (by decide) p1360 c1616 (by decide)
  have p1872 : computed 1104 1872 = 4735174793206490 :=
    computed_join (b := 1616) (by decide) (by decide) p1616 c1872 (by decide)
  have p2128 : computed 1104 2128 = 5891056280509012 :=
    computed_join (b := 1872) (by decide) (by decide) p1872 c2128 (by decide)
  have p2384 : computed 1104 2384 = 6984563078315618 :=
    computed_join (b := 2128) (by decide) (by decide) p2128 c2384 (by decide)
  have p2640 : computed 1104 2640 = 7780233549344566 :=
    computed_join (b := 2384) (by decide) (by decide) p2384 c2640 (by decide)
  have p2896 : computed 1104 2896 = 8717367977839757 :=
    computed_join (b := 2640) (by decide) (by decide) p2640 c2896 (by decide)
  have p3152 : computed 1104 3152 = 9388535797583437 :=
    computed_join (b := 2896) (by decide) (by decide) p2896 c3152 (by decide)
  have p3408 : computed 1104 3408 = 10119307162817779 :=
    computed_join (b := 3152) (by decide) (by decide) p3152 c3408 (by decide)
  have p3664 : computed 1104 3664 = 10780015155578149 :=
    computed_join (b := 3408) (by decide) (by decide) p3408 c3664 (by decide)
  have p3920 : computed 1104 3920 = 11400952104683215 :=
    computed_join (b := 3664) (by decide) (by decide) p3664 c3920 (by decide)
  have p4176 : computed 1104 4176 = 11949425943827654 :=
    computed_join (b := 3920) (by decide) (by decide) p3920 c4176 (by decide)
  have p4432 : computed 1104 4432 = 12450255011869141 :=
    computed_join (b := 4176) (by decide) (by decide) p4176 c4432 (by decide)
  have p4688 : computed 1104 4688 = 12956959629760083 :=
    computed_join (b := 4432) (by decide) (by decide) p4432 c4688 (by decide)
  have p4944 : computed 1104 4944 = 13392501462948999 :=
    computed_join (b := 4688) (by decide) (by decide) p4688 c4944 (by decide)
  have p5200 : computed 1104 5200 = 13853193623040162 :=
    computed_join (b := 4944) (by decide) (by decide) p4944 c5200 (by decide)
  have p5456 : computed 1104 5456 = 14263698886204253 :=
    computed_join (b := 5200) (by decide) (by decide) p5200 c5456 (by decide)
  have p5712 : computed 1104 5712 = 14684265260439617 :=
    computed_join (b := 5456) (by decide) (by decide) p5456 c5712 (by decide)
  have p5968 : computed 1104 5968 = 15062887877288917 :=
    computed_join (b := 5712) (by decide) (by decide) p5712 c5968 (by decide)
  have p6224 : computed 1104 6224 = 15425786777416352 :=
    computed_join (b := 5968) (by decide) (by decide) p5968 c6224 (by decide)
  have p6480 : computed 1104 6480 = 15788487930084457 :=
    computed_join (b := 6224) (by decide) (by decide) p6224 c6480 (by decide)
  have p6736 : computed 1104 6736 = 16113779370579766 :=
    computed_join (b := 6480) (by decide) (by decide) p6480 c6736 (by decide)
  have p6992 : computed 1104 6992 = 16461829831682905 :=
    computed_join (b := 6736) (by decide) (by decide) p6736 c6992 (by decide)
  have p7248 : computed 1104 7248 = 16765742546263548 :=
    computed_join (b := 6992) (by decide) (by decide) p6992 c7248 (by decide)
  have p7504 : computed 1104 7504 = 17007034091315420 :=
    computed_join (b := 7248) (by decide) (by decide) p7248 c7504 (by decide)
  have p7760 : computed 1104 7760 = 17363257554847945 :=
    computed_join (b := 7504) (by decide) (by decide) p7504 c7760 (by decide)
  have p8016 : computed 1104 8016 = 17599793658715275 :=
    computed_join (b := 7760) (by decide) (by decide) p7760 c8016 (by decide)
  have p8272 : computed 1104 8272 = 17868190656996973 :=
    computed_join (b := 8016) (by decide) (by decide) p8016 c8272 (by decide)
  have p8528 : computed 1104 8528 = 18110898951466477 :=
    computed_join (b := 8272) (by decide) (by decide) p8272 c8528 (by decide)
  have p8784 : computed 1104 8784 = 18401233173557734 :=
    computed_join (b := 8528) (by decide) (by decide) p8528 c8784 (by decide)
  have p9040 : computed 1104 9040 = 18639712755739736 :=
    computed_join (b := 8784) (by decide) (by decide) p8784 c9040 (by decide)
  have p9296 : computed 1104 9296 = 18888837597971317 :=
    computed_join (b := 9040) (by decide) (by decide) p9040 c9296 (by decide)
  have p9552 : computed 1104 9552 = 19157000023520263 :=
    computed_join (b := 9296) (by decide) (by decide) p9296 c9552 (by decide)
  have p9808 : computed 1104 9808 = 19369255321876664 :=
    computed_join (b := 9552) (by decide) (by decide) p9552 c9808 (by decide)
  exact p9808

run_cmd do IO.println s!"semiprime part end {← IO.monoMsNow}"

#print axioms checked

end FourthSemiprimePart1
