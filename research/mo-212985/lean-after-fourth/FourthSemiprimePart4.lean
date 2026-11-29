import FourthComputeSemiprimes

namespace FourthSemiprimePart4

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

private theorem c27984 : computed 27728 27984 = 65142165949613 := by kernel_rfl

private theorem c28240 : computed 27984 28240 = 45527849330481 := by kernel_rfl

private theorem c28496 : computed 28240 28496 = 42235764120189 := by kernel_rfl

private theorem c28752 : computed 28496 28752 = 59765051141609 := by kernel_rfl

private theorem c29008 : computed 28752 29008 = 39858395546722 := by kernel_rfl

private theorem c29264 : computed 29008 29264 = 47394902447996 := by kernel_rfl

private theorem c29520 : computed 29264 29520 = 40863943891051 := by kernel_rfl

private theorem c29776 : computed 29520 29776 = 37942427442876 := by kernel_rfl

private theorem c30032 : computed 29776 30032 = 33550735747887 := by kernel_rfl

private theorem c30288 : computed 30032 30288 = 40038999885025 := by kernel_rfl

private theorem c30544 : computed 30288 30544 = 34158802052679 := by kernel_rfl

private theorem c30800 : computed 30544 30800 = 31427611320095 := by kernel_rfl

private theorem c31056 : computed 30800 31056 = 35758611820714 := by kernel_rfl

private theorem c31312 : computed 31056 31312 = 38337145370606 := by kernel_rfl

private theorem c31568 : computed 31312 31568 = 29005449139828 := by kernel_rfl

private theorem c31824 : computed 31568 31824 = 27610004123868 := by kernel_rfl

private theorem c32080 : computed 31824 32080 = 24978619431521 := by kernel_rfl

private theorem c32336 : computed 32080 32336 = 27986617348975 := by kernel_rfl

private theorem c32592 : computed 32336 32592 = 30415860467960 := by kernel_rfl

private theorem c32848 : computed 32592 32848 = 23685967481078 := by kernel_rfl

private theorem c33104 : computed 32848 33104 = 22140952646197 := by kernel_rfl

private theorem c33360 : computed 33104 33360 = 21542945321664 := by kernel_rfl

private theorem c33616 : computed 33360 33616 = 20022873124675 := by kernel_rfl

private theorem c33872 : computed 33616 33872 = 19822859264107 := by kernel_rfl

private theorem c34128 : computed 33872 34128 = 11724417760030 := by kernel_rfl

private theorem c34384 : computed 34128 34384 = 17056575235588 := by kernel_rfl

private theorem c34640 : computed 34384 34640 = 12544290096420 := by kernel_rfl

private theorem c34896 : computed 34640 34896 = 11484492589937 := by kernel_rfl

private theorem c35152 : computed 34896 35152 = 9555307337783 := by kernel_rfl

private theorem c35408 : computed 35152 35408 = 7783054188484 := by kernel_rfl

private theorem c35664 : computed 35408 35664 = 6263993002451 := by kernel_rfl

private theorem c35920 : computed 35664 35920 = 4857528135317 := by kernel_rfl

private theorem c36176 : computed 35920 36176 = 3974071735383 := by kernel_rfl

private theorem c36432 : computed 36176 36432 = 2100295042953 := by kernel_rfl

private theorem c36652 : computed 36432 36652 = 816049147382 := by kernel_rfl

theorem checked : computed 27728 36652 = 927374628689144 := by
  have p27984 := c27984
  have p28240 : computed 27728 28240 = 110670015280094 :=
    computed_join (b := 27984) (by decide) (by decide) p27984 c28240 (by decide)
  have p28496 : computed 27728 28496 = 152905779400283 :=
    computed_join (b := 28240) (by decide) (by decide) p28240 c28496 (by decide)
  have p28752 : computed 27728 28752 = 212670830541892 :=
    computed_join (b := 28496) (by decide) (by decide) p28496 c28752 (by decide)
  have p29008 : computed 27728 29008 = 252529226088614 :=
    computed_join (b := 28752) (by decide) (by decide) p28752 c29008 (by decide)
  have p29264 : computed 27728 29264 = 299924128536610 :=
    computed_join (b := 29008) (by decide) (by decide) p29008 c29264 (by decide)
  have p29520 : computed 27728 29520 = 340788072427661 :=
    computed_join (b := 29264) (by decide) (by decide) p29264 c29520 (by decide)
  have p29776 : computed 27728 29776 = 378730499870537 :=
    computed_join (b := 29520) (by decide) (by decide) p29520 c29776 (by decide)
  have p30032 : computed 27728 30032 = 412281235618424 :=
    computed_join (b := 29776) (by decide) (by decide) p29776 c30032 (by decide)
  have p30288 : computed 27728 30288 = 452320235503449 :=
    computed_join (b := 30032) (by decide) (by decide) p30032 c30288 (by decide)
  have p30544 : computed 27728 30544 = 486479037556128 :=
    computed_join (b := 30288) (by decide) (by decide) p30288 c30544 (by decide)
  have p30800 : computed 27728 30800 = 517906648876223 :=
    computed_join (b := 30544) (by decide) (by decide) p30544 c30800 (by decide)
  have p31056 : computed 27728 31056 = 553665260696937 :=
    computed_join (b := 30800) (by decide) (by decide) p30800 c31056 (by decide)
  have p31312 : computed 27728 31312 = 592002406067543 :=
    computed_join (b := 31056) (by decide) (by decide) p31056 c31312 (by decide)
  have p31568 : computed 27728 31568 = 621007855207371 :=
    computed_join (b := 31312) (by decide) (by decide) p31312 c31568 (by decide)
  have p31824 : computed 27728 31824 = 648617859331239 :=
    computed_join (b := 31568) (by decide) (by decide) p31568 c31824 (by decide)
  have p32080 : computed 27728 32080 = 673596478762760 :=
    computed_join (b := 31824) (by decide) (by decide) p31824 c32080 (by decide)
  have p32336 : computed 27728 32336 = 701583096111735 :=
    computed_join (b := 32080) (by decide) (by decide) p32080 c32336 (by decide)
  have p32592 : computed 27728 32592 = 731998956579695 :=
    computed_join (b := 32336) (by decide) (by decide) p32336 c32592 (by decide)
  have p32848 : computed 27728 32848 = 755684924060773 :=
    computed_join (b := 32592) (by decide) (by decide) p32592 c32848 (by decide)
  have p33104 : computed 27728 33104 = 777825876706970 :=
    computed_join (b := 32848) (by decide) (by decide) p32848 c33104 (by decide)
  have p33360 : computed 27728 33360 = 799368822028634 :=
    computed_join (b := 33104) (by decide) (by decide) p33104 c33360 (by decide)
  have p33616 : computed 27728 33616 = 819391695153309 :=
    computed_join (b := 33360) (by decide) (by decide) p33360 c33616 (by decide)
  have p33872 : computed 27728 33872 = 839214554417416 :=
    computed_join (b := 33616) (by decide) (by decide) p33616 c33872 (by decide)
  have p34128 : computed 27728 34128 = 850938972177446 :=
    computed_join (b := 33872) (by decide) (by decide) p33872 c34128 (by decide)
  have p34384 : computed 27728 34384 = 867995547413034 :=
    computed_join (b := 34128) (by decide) (by decide) p34128 c34384 (by decide)
  have p34640 : computed 27728 34640 = 880539837509454 :=
    computed_join (b := 34384) (by decide) (by decide) p34384 c34640 (by decide)
  have p34896 : computed 27728 34896 = 892024330099391 :=
    computed_join (b := 34640) (by decide) (by decide) p34640 c34896 (by decide)
  have p35152 : computed 27728 35152 = 901579637437174 :=
    computed_join (b := 34896) (by decide) (by decide) p34896 c35152 (by decide)
  have p35408 : computed 27728 35408 = 909362691625658 :=
    computed_join (b := 35152) (by decide) (by decide) p35152 c35408 (by decide)
  have p35664 : computed 27728 35664 = 915626684628109 :=
    computed_join (b := 35408) (by decide) (by decide) p35408 c35664 (by decide)
  have p35920 : computed 27728 35920 = 920484212763426 :=
    computed_join (b := 35664) (by decide) (by decide) p35664 c35920 (by decide)
  have p36176 : computed 27728 36176 = 924458284498809 :=
    computed_join (b := 35920) (by decide) (by decide) p35920 c36176 (by decide)
  have p36432 : computed 27728 36432 = 926558579541762 :=
    computed_join (b := 36176) (by decide) (by decide) p36176 c36432 (by decide)
  have p36652 : computed 27728 36652 = 927374628689144 :=
    computed_join (b := 36432) (by decide) (by decide) p36432 c36652 (by decide)
  exact p36652

run_cmd do IO.println s!"semiprime part end {← IO.monoMsNow}"

#print axioms checked

end FourthSemiprimePart4
