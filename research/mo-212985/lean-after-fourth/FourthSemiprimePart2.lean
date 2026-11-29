import FourthComputeSemiprimes

namespace FourthSemiprimePart2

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

private theorem c10064 : computed 9808 10064 = 199646186144897 := by kernel_rfl

private theorem c10320 : computed 10064 10320 = 241416536633060 := by kernel_rfl

private theorem c10576 : computed 10320 10576 = 190190386284734 := by kernel_rfl

private theorem c10832 : computed 10576 10832 = 193446420745177 := by kernel_rfl

private theorem c11088 : computed 10832 11088 = 203459813272298 := by kernel_rfl

private theorem c11344 : computed 11088 11344 = 184511614450024 := by kernel_rfl

private theorem c11600 : computed 11344 11600 = 180643606235193 := by kernel_rfl

private theorem c11856 : computed 11600 11856 = 169844455299681 := by kernel_rfl

private theorem c12112 : computed 11856 12112 = 193305774198907 := by kernel_rfl

private theorem c12368 : computed 12112 12368 = 163417031759502 := by kernel_rfl

private theorem c12624 : computed 12368 12624 = 211345076312217 := by kernel_rfl

private theorem c12880 : computed 12624 12880 = 150819565715670 := by kernel_rfl

private theorem c13136 : computed 12880 13136 = 184979561392187 := by kernel_rfl

private theorem c13392 : computed 13136 13392 = 151201629885093 := by kernel_rfl

private theorem c13648 : computed 13392 13648 = 148352156254290 := by kernel_rfl

private theorem c13904 : computed 13648 13904 = 180562938925222 := by kernel_rfl

private theorem c14160 : computed 13904 14160 = 137302790330456 := by kernel_rfl

private theorem c14416 : computed 14160 14416 = 123355426878945 := by kernel_rfl

private theorem c14672 : computed 14416 14672 = 159641629098689 := by kernel_rfl

private theorem c14928 : computed 14672 14928 = 156794646763324 := by kernel_rfl

private theorem c15184 : computed 14928 15184 = 132525692876188 := by kernel_rfl

private theorem c15440 : computed 15184 15440 = 161706416745639 := by kernel_rfl

private theorem c15696 : computed 15440 15696 = 143431770813048 := by kernel_rfl

private theorem c15952 : computed 15696 15952 = 136040223502130 := by kernel_rfl

private theorem c16208 : computed 15952 16208 = 123907809785820 := by kernel_rfl

private theorem c16464 : computed 16208 16464 = 121849551196340 := by kernel_rfl

private theorem c16720 : computed 16464 16720 = 119604892451788 := by kernel_rfl

private theorem c16976 : computed 16720 16976 = 108090909378258 := by kernel_rfl

private theorem c17232 : computed 16976 17232 = 129556519104137 := by kernel_rfl

private theorem c17488 : computed 17232 17488 = 122621007154378 := by kernel_rfl

private theorem c17744 : computed 17488 17744 = 111835205493412 := by kernel_rfl

private theorem c18000 : computed 17744 18000 = 123053585815925 := by kernel_rfl

private theorem c18256 : computed 18000 18256 = 120918731048931 := by kernel_rfl

private theorem c18512 : computed 18256 18512 = 114784028362945 := by kernel_rfl

private theorem c18768 : computed 18512 18768 = 91984677768252 := by kernel_rfl

theorem checked : computed 9808 18768 = 5386148268076757 := by
  have p10064 := c10064
  have p10320 : computed 9808 10320 = 441062722777957 :=
    computed_join (b := 10064) (by decide) (by decide) p10064 c10320 (by decide)
  have p10576 : computed 9808 10576 = 631253109062691 :=
    computed_join (b := 10320) (by decide) (by decide) p10320 c10576 (by decide)
  have p10832 : computed 9808 10832 = 824699529807868 :=
    computed_join (b := 10576) (by decide) (by decide) p10576 c10832 (by decide)
  have p11088 : computed 9808 11088 = 1028159343080166 :=
    computed_join (b := 10832) (by decide) (by decide) p10832 c11088 (by decide)
  have p11344 : computed 9808 11344 = 1212670957530190 :=
    computed_join (b := 11088) (by decide) (by decide) p11088 c11344 (by decide)
  have p11600 : computed 9808 11600 = 1393314563765383 :=
    computed_join (b := 11344) (by decide) (by decide) p11344 c11600 (by decide)
  have p11856 : computed 9808 11856 = 1563159019065064 :=
    computed_join (b := 11600) (by decide) (by decide) p11600 c11856 (by decide)
  have p12112 : computed 9808 12112 = 1756464793263971 :=
    computed_join (b := 11856) (by decide) (by decide) p11856 c12112 (by decide)
  have p12368 : computed 9808 12368 = 1919881825023473 :=
    computed_join (b := 12112) (by decide) (by decide) p12112 c12368 (by decide)
  have p12624 : computed 9808 12624 = 2131226901335690 :=
    computed_join (b := 12368) (by decide) (by decide) p12368 c12624 (by decide)
  have p12880 : computed 9808 12880 = 2282046467051360 :=
    computed_join (b := 12624) (by decide) (by decide) p12624 c12880 (by decide)
  have p13136 : computed 9808 13136 = 2467026028443547 :=
    computed_join (b := 12880) (by decide) (by decide) p12880 c13136 (by decide)
  have p13392 : computed 9808 13392 = 2618227658328640 :=
    computed_join (b := 13136) (by decide) (by decide) p13136 c13392 (by decide)
  have p13648 : computed 9808 13648 = 2766579814582930 :=
    computed_join (b := 13392) (by decide) (by decide) p13392 c13648 (by decide)
  have p13904 : computed 9808 13904 = 2947142753508152 :=
    computed_join (b := 13648) (by decide) (by decide) p13648 c13904 (by decide)
  have p14160 : computed 9808 14160 = 3084445543838608 :=
    computed_join (b := 13904) (by decide) (by decide) p13904 c14160 (by decide)
  have p14416 : computed 9808 14416 = 3207800970717553 :=
    computed_join (b := 14160) (by decide) (by decide) p14160 c14416 (by decide)
  have p14672 : computed 9808 14672 = 3367442599816242 :=
    computed_join (b := 14416) (by decide) (by decide) p14416 c14672 (by decide)
  have p14928 : computed 9808 14928 = 3524237246579566 :=
    computed_join (b := 14672) (by decide) (by decide) p14672 c14928 (by decide)
  have p15184 : computed 9808 15184 = 3656762939455754 :=
    computed_join (b := 14928) (by decide) (by decide) p14928 c15184 (by decide)
  have p15440 : computed 9808 15440 = 3818469356201393 :=
    computed_join (b := 15184) (by decide) (by decide) p15184 c15440 (by decide)
  have p15696 : computed 9808 15696 = 3961901127014441 :=
    computed_join (b := 15440) (by decide) (by decide) p15440 c15696 (by decide)
  have p15952 : computed 9808 15952 = 4097941350516571 :=
    computed_join (b := 15696) (by decide) (by decide) p15696 c15952 (by decide)
  have p16208 : computed 9808 16208 = 4221849160302391 :=
    computed_join (b := 15952) (by decide) (by decide) p15952 c16208 (by decide)
  have p16464 : computed 9808 16464 = 4343698711498731 :=
    computed_join (b := 16208) (by decide) (by decide) p16208 c16464 (by decide)
  have p16720 : computed 9808 16720 = 4463303603950519 :=
    computed_join (b := 16464) (by decide) (by decide) p16464 c16720 (by decide)
  have p16976 : computed 9808 16976 = 4571394513328777 :=
    computed_join (b := 16720) (by decide) (by decide) p16720 c16976 (by decide)
  have p17232 : computed 9808 17232 = 4700951032432914 :=
    computed_join (b := 16976) (by decide) (by decide) p16976 c17232 (by decide)
  have p17488 : computed 9808 17488 = 4823572039587292 :=
    computed_join (b := 17232) (by decide) (by decide) p17232 c17488 (by decide)
  have p17744 : computed 9808 17744 = 4935407245080704 :=
    computed_join (b := 17488) (by decide) (by decide) p17488 c17744 (by decide)
  have p18000 : computed 9808 18000 = 5058460830896629 :=
    computed_join (b := 17744) (by decide) (by decide) p17744 c18000 (by decide)
  have p18256 : computed 9808 18256 = 5179379561945560 :=
    computed_join (b := 18000) (by decide) (by decide) p18000 c18256 (by decide)
  have p18512 : computed 9808 18512 = 5294163590308505 :=
    computed_join (b := 18256) (by decide) (by decide) p18256 c18512 (by decide)
  have p18768 : computed 9808 18768 = 5386148268076757 :=
    computed_join (b := 18512) (by decide) (by decide) p18512 c18768 (by decide)
  exact p18768

run_cmd do IO.println s!"semiprime part end {← IO.monoMsNow}"

#print axioms checked

end FourthSemiprimePart2
