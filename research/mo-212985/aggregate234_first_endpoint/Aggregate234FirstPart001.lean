import SomaDaMascaraPrima
import TabelaParaSomasAgregadas

namespace OMA.S_mo_212985.BitSieve.Certified.Aggregate234FirstPart001

open Progress AggregateRows
open Lean Elab Tactic

set_option maxRecDepth 160000
set_option maxHeartbeats 0

local elab "kernel_rfl" : tactic => do
  let goal ← getMainGoal
  match ← goal.getType with
  | .app (.app (.app (.const ``Eq us) α) _) rhs =>
    goal.assign (mkApp2 (mkConst ``Eq.refl us) α rhs)
    replaceMainGoal []
  | _ => throwError "expected an equality"

private theorem delta_67371008 : primes (67371008 : ℤ) = primes (67108864 : ℤ) + 979691264666 :=
  aggregate_segment (a := 67108864) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (67108864+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (67108864+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_67633152 : primes (67633152 : ℤ) = primes (67371008 : ℤ) + 983025027735 :=
  aggregate_segment (a := 67371008) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (67371008+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (67371008+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_67895296 : primes (67895296 : ℤ) = primes (67633152 : ℤ) + 986641748506 :=
  aggregate_segment (a := 67633152) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (67633152+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (67633152+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_68157440 : primes (68157440 : ℤ) = primes (67895296 : ℤ) + 989165295577 :=
  aggregate_segment (a := 67895296) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (67895296+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (67895296+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_68419584 : primes (68419584 : ℤ) = primes (68157440 : ℤ) + 991822420252 :=
  aggregate_segment (a := 68157440) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (68157440+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (68157440+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_68681728 : primes (68681728 : ℤ) = primes (68419584 : ℤ) + 993573975982 :=
  aggregate_segment (a := 68419584) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (68419584+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (68419584+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_68943872 : primes (68943872 : ℤ) = primes (68681728 : ℤ) + 995581875766 :=
  aggregate_segment (a := 68681728) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (68681728+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (68681728+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_69206016 : primes (69206016 : ℤ) = primes (68943872 : ℤ) + 1002547843840 :=
  aggregate_segment (a := 68943872) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (68943872+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (68943872+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_69468160 : primes (69468160 : ℤ) = primes (69206016 : ℤ) + 1011083532176 :=
  aggregate_segment (a := 69206016) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (69206016+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (69206016+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_69730304 : primes (69730304 : ℤ) = primes (69468160 : ℤ) + 1014549647929 :=
  aggregate_segment (a := 69468160) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (69468160+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (69468160+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_69992448 : primes (69992448 : ℤ) = primes (69730304 : ℤ) + 1007322604019 :=
  aggregate_segment (a := 69730304) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (69730304+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (69730304+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_70254592 : primes (70254592 : ℤ) = primes (69992448 : ℤ) + 1019386453661 :=
  aggregate_segment (a := 69992448) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (69992448+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (69992448+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_70516736 : primes (70516736 : ℤ) = primes (70254592 : ℤ) + 1025448886357 :=
  aggregate_segment (a := 70254592) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (70254592+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (70254592+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_70778880 : primes (70778880 : ℤ) = primes (70516736 : ℤ) + 1018804671911 :=
  aggregate_segment (a := 70516736) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (70516736+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (70516736+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_71041024 : primes (71041024 : ℤ) = primes (70778880 : ℤ) + 1027768950992 :=
  aggregate_segment (a := 70778880) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (70778880+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (70778880+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_71303168 : primes (71303168 : ℤ) = primes (71041024 : ℤ) + 1032636971413 :=
  aggregate_segment (a := 71041024) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (71041024+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (71041024+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_71565312 : primes (71565312 : ℤ) = primes (71303168 : ℤ) + 1040728272757 :=
  aggregate_segment (a := 71303168) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (71303168+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (71303168+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_71827456 : primes (71827456 : ℤ) = primes (71565312 : ℤ) + 1034503894479 :=
  aggregate_segment (a := 71565312) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (71565312+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (71565312+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_72089600 : primes (72089600 : ℤ) = primes (71827456 : ℤ) + 1043473894433 :=
  aggregate_segment (a := 71827456) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (71827456+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (71827456+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_72351744 : primes (72351744 : ℤ) = primes (72089600 : ℤ) + 1055790903855 :=
  aggregate_segment (a := 72089600) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (72089600+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (72089600+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_72613888 : primes (72613888 : ℤ) = primes (72351744 : ℤ) + 1045707809135 :=
  aggregate_segment (a := 72351744) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (72351744+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (72351744+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_72876032 : primes (72876032 : ℤ) = primes (72613888 : ℤ) + 1054075815546 :=
  aggregate_segment (a := 72613888) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (72613888+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (72613888+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_73138176 : primes (73138176 : ℤ) = primes (72876032 : ℤ) + 1058962597317 :=
  aggregate_segment (a := 72876032) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (72876032+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (72876032+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_73400320 : primes (73400320 : ℤ) = primes (73138176 : ℤ) + 1058600487102 :=
  aggregate_segment (a := 73138176) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (73138176+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (73138176+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_73662464 : primes (73662464 : ℤ) = primes (73400320 : ℤ) + 1064669263393 :=
  aggregate_segment (a := 73400320) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (73400320+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (73400320+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_73924608 : primes (73924608 : ℤ) = primes (73662464 : ℤ) + 1069491015159 :=
  aggregate_segment (a := 73662464) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (73662464+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (73662464+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_74186752 : primes (74186752 : ℤ) = primes (73924608 : ℤ) + 1063367111185 :=
  aggregate_segment (a := 73924608) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (73924608+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (73924608+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_74448896 : primes (74448896 : ℤ) = primes (74186752 : ℤ) + 1075681306466 :=
  aggregate_segment (a := 74186752) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (74186752+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (74186752+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_74711040 : primes (74711040 : ℤ) = primes (74448896 : ℤ) + 1073358018202 :=
  aggregate_segment (a := 74448896) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (74448896+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (74448896+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_74973184 : primes (74973184 : ℤ) = primes (74711040 : ℤ) + 1085507582726 :=
  aggregate_segment (a := 74711040) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (74711040+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (74711040+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_75235328 : primes (75235328 : ℤ) = primes (74973184 : ℤ) + 1087443772237 :=
  aggregate_segment (a := 74973184) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (74973184+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (74973184+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_75497472 : primes (75497472 : ℤ) = primes (75235328 : ℤ) + 1092735639229 :=
  aggregate_segment (a := 75235328) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (75235328+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (75235328+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_75759616 : primes (75759616 : ℤ) = primes (75497472 : ℤ) + 1092379190246 :=
  aggregate_segment (a := 75497472) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (75497472+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (75497472+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_76021760 : primes (76021760 : ℤ) = primes (75759616 : ℤ) + 1104969706820 :=
  aggregate_segment (a := 75759616) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (75759616+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (75759616+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_76283904 : primes (76283904 : ℤ) = primes (76021760 : ℤ) + 1093477928627 :=
  aggregate_segment (a := 76021760) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (76021760+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (76021760+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_76546048 : primes (76546048 : ℤ) = primes (76283904 : ℤ) + 1100300322915 :=
  aggregate_segment (a := 76283904) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (76283904+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (76283904+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_76808192 : primes (76808192 : ℤ) = primes (76546048 : ℤ) + 1099090246296 :=
  aggregate_segment (a := 76546048) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (76546048+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (76546048+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_77070336 : primes (77070336 : ℤ) = primes (76808192 : ℤ) + 1114923094655 :=
  aggregate_segment (a := 76808192) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (76808192+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (76808192+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_77332480 : primes (77332480 : ℤ) = primes (77070336 : ℤ) + 1113470035957 :=
  aggregate_segment (a := 77070336) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (77070336+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (77070336+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_77594624 : primes (77594624 : ℤ) = primes (77332480 : ℤ) + 1119193942760 :=
  aggregate_segment (a := 77332480) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (77332480+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (77332480+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_77856768 : primes (77856768 : ℤ) = primes (77594624 : ℤ) + 1116067888885 :=
  aggregate_segment (a := 77594624) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (77594624+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (77594624+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_78118912 : primes (78118912 : ℤ) = primes (77856768 : ℤ) + 1128636445634 :=
  aggregate_segment (a := 77856768) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (77856768+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (77856768+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_78381056 : primes (78381056 : ℤ) = primes (78118912 : ℤ) + 1123510898248 :=
  aggregate_segment (a := 78118912) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (78118912+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (78118912+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_78643200 : primes (78643200 : ℤ) = primes (78381056 : ℤ) + 1128065306070 :=
  aggregate_segment (a := 78381056) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (78381056+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (78381056+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_78905344 : primes (78905344 : ℤ) = primes (78643200 : ℤ) + 1136233745416 :=
  aggregate_segment (a := 78643200) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (78643200+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (78643200+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_79167488 : primes (79167488 : ℤ) = primes (78905344 : ℤ) + 1140338052254 :=
  aggregate_segment (a := 78905344) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (78905344+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (78905344+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_79429632 : primes (79429632 : ℤ) = primes (79167488 : ℤ) + 1143968640762 :=
  aggregate_segment (a := 79167488) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (79167488+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (79167488+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_79691776 : primes (79691776 : ℤ) = primes (79429632 : ℤ) + 1143846412041 :=
  aggregate_segment (a := 79429632) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (79429632+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (79429632+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_79953920 : primes (79953920 : ℤ) = primes (79691776 : ℤ) + 1150568804602 :=
  aggregate_segment (a := 79691776) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (79691776+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (79691776+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_80216064 : primes (80216064 : ℤ) = primes (79953920 : ℤ) + 1144577845182 :=
  aggregate_segment (a := 79953920) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (79953920+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (79953920+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

theorem endpoint (anchor : primes (67108864 : ℤ) = 128615914639624) : primes (80216064 : ℤ) = 181892681700997 := by
  have prefix_67371008 : primes (67371008 : ℤ) = 129595605904290 := by
    calc
      primes (67371008 : ℤ) = primes (67108864 : ℤ) + 979691264666 := delta_67371008
      _ = (128615914639624 : ℤ) + 979691264666 := congrArg (· + (979691264666 : ℤ)) anchor
      _ = 129595605904290 := rfl
  have prefix_67633152 : primes (67633152 : ℤ) = 130578630932025 := by
    calc
      primes (67633152 : ℤ) = primes (67371008 : ℤ) + 983025027735 := delta_67633152
      _ = (129595605904290 : ℤ) + 983025027735 := congrArg (· + (983025027735 : ℤ)) prefix_67371008
      _ = 130578630932025 := rfl
  have prefix_67895296 : primes (67895296 : ℤ) = 131565272680531 := by
    calc
      primes (67895296 : ℤ) = primes (67633152 : ℤ) + 986641748506 := delta_67895296
      _ = (130578630932025 : ℤ) + 986641748506 := congrArg (· + (986641748506 : ℤ)) prefix_67633152
      _ = 131565272680531 := rfl
  have prefix_68157440 : primes (68157440 : ℤ) = 132554437976108 := by
    calc
      primes (68157440 : ℤ) = primes (67895296 : ℤ) + 989165295577 := delta_68157440
      _ = (131565272680531 : ℤ) + 989165295577 := congrArg (· + (989165295577 : ℤ)) prefix_67895296
      _ = 132554437976108 := rfl
  have prefix_68419584 : primes (68419584 : ℤ) = 133546260396360 := by
    calc
      primes (68419584 : ℤ) = primes (68157440 : ℤ) + 991822420252 := delta_68419584
      _ = (132554437976108 : ℤ) + 991822420252 := congrArg (· + (991822420252 : ℤ)) prefix_68157440
      _ = 133546260396360 := rfl
  have prefix_68681728 : primes (68681728 : ℤ) = 134539834372342 := by
    calc
      primes (68681728 : ℤ) = primes (68419584 : ℤ) + 993573975982 := delta_68681728
      _ = (133546260396360 : ℤ) + 993573975982 := congrArg (· + (993573975982 : ℤ)) prefix_68419584
      _ = 134539834372342 := rfl
  have prefix_68943872 : primes (68943872 : ℤ) = 135535416248108 := by
    calc
      primes (68943872 : ℤ) = primes (68681728 : ℤ) + 995581875766 := delta_68943872
      _ = (134539834372342 : ℤ) + 995581875766 := congrArg (· + (995581875766 : ℤ)) prefix_68681728
      _ = 135535416248108 := rfl
  have prefix_69206016 : primes (69206016 : ℤ) = 136537964091948 := by
    calc
      primes (69206016 : ℤ) = primes (68943872 : ℤ) + 1002547843840 := delta_69206016
      _ = (135535416248108 : ℤ) + 1002547843840 := congrArg (· + (1002547843840 : ℤ)) prefix_68943872
      _ = 136537964091948 := rfl
  have prefix_69468160 : primes (69468160 : ℤ) = 137549047624124 := by
    calc
      primes (69468160 : ℤ) = primes (69206016 : ℤ) + 1011083532176 := delta_69468160
      _ = (136537964091948 : ℤ) + 1011083532176 := congrArg (· + (1011083532176 : ℤ)) prefix_69206016
      _ = 137549047624124 := rfl
  have prefix_69730304 : primes (69730304 : ℤ) = 138563597272053 := by
    calc
      primes (69730304 : ℤ) = primes (69468160 : ℤ) + 1014549647929 := delta_69730304
      _ = (137549047624124 : ℤ) + 1014549647929 := congrArg (· + (1014549647929 : ℤ)) prefix_69468160
      _ = 138563597272053 := rfl
  have prefix_69992448 : primes (69992448 : ℤ) = 139570919876072 := by
    calc
      primes (69992448 : ℤ) = primes (69730304 : ℤ) + 1007322604019 := delta_69992448
      _ = (138563597272053 : ℤ) + 1007322604019 := congrArg (· + (1007322604019 : ℤ)) prefix_69730304
      _ = 139570919876072 := rfl
  have prefix_70254592 : primes (70254592 : ℤ) = 140590306329733 := by
    calc
      primes (70254592 : ℤ) = primes (69992448 : ℤ) + 1019386453661 := delta_70254592
      _ = (139570919876072 : ℤ) + 1019386453661 := congrArg (· + (1019386453661 : ℤ)) prefix_69992448
      _ = 140590306329733 := rfl
  have prefix_70516736 : primes (70516736 : ℤ) = 141615755216090 := by
    calc
      primes (70516736 : ℤ) = primes (70254592 : ℤ) + 1025448886357 := delta_70516736
      _ = (140590306329733 : ℤ) + 1025448886357 := congrArg (· + (1025448886357 : ℤ)) prefix_70254592
      _ = 141615755216090 := rfl
  have prefix_70778880 : primes (70778880 : ℤ) = 142634559888001 := by
    calc
      primes (70778880 : ℤ) = primes (70516736 : ℤ) + 1018804671911 := delta_70778880
      _ = (141615755216090 : ℤ) + 1018804671911 := congrArg (· + (1018804671911 : ℤ)) prefix_70516736
      _ = 142634559888001 := rfl
  have prefix_71041024 : primes (71041024 : ℤ) = 143662328838993 := by
    calc
      primes (71041024 : ℤ) = primes (70778880 : ℤ) + 1027768950992 := delta_71041024
      _ = (142634559888001 : ℤ) + 1027768950992 := congrArg (· + (1027768950992 : ℤ)) prefix_70778880
      _ = 143662328838993 := rfl
  have prefix_71303168 : primes (71303168 : ℤ) = 144694965810406 := by
    calc
      primes (71303168 : ℤ) = primes (71041024 : ℤ) + 1032636971413 := delta_71303168
      _ = (143662328838993 : ℤ) + 1032636971413 := congrArg (· + (1032636971413 : ℤ)) prefix_71041024
      _ = 144694965810406 := rfl
  have prefix_71565312 : primes (71565312 : ℤ) = 145735694083163 := by
    calc
      primes (71565312 : ℤ) = primes (71303168 : ℤ) + 1040728272757 := delta_71565312
      _ = (144694965810406 : ℤ) + 1040728272757 := congrArg (· + (1040728272757 : ℤ)) prefix_71303168
      _ = 145735694083163 := rfl
  have prefix_71827456 : primes (71827456 : ℤ) = 146770197977642 := by
    calc
      primes (71827456 : ℤ) = primes (71565312 : ℤ) + 1034503894479 := delta_71827456
      _ = (145735694083163 : ℤ) + 1034503894479 := congrArg (· + (1034503894479 : ℤ)) prefix_71565312
      _ = 146770197977642 := rfl
  have prefix_72089600 : primes (72089600 : ℤ) = 147813671872075 := by
    calc
      primes (72089600 : ℤ) = primes (71827456 : ℤ) + 1043473894433 := delta_72089600
      _ = (146770197977642 : ℤ) + 1043473894433 := congrArg (· + (1043473894433 : ℤ)) prefix_71827456
      _ = 147813671872075 := rfl
  have prefix_72351744 : primes (72351744 : ℤ) = 148869462775930 := by
    calc
      primes (72351744 : ℤ) = primes (72089600 : ℤ) + 1055790903855 := delta_72351744
      _ = (147813671872075 : ℤ) + 1055790903855 := congrArg (· + (1055790903855 : ℤ)) prefix_72089600
      _ = 148869462775930 := rfl
  have prefix_72613888 : primes (72613888 : ℤ) = 149915170585065 := by
    calc
      primes (72613888 : ℤ) = primes (72351744 : ℤ) + 1045707809135 := delta_72613888
      _ = (148869462775930 : ℤ) + 1045707809135 := congrArg (· + (1045707809135 : ℤ)) prefix_72351744
      _ = 149915170585065 := rfl
  have prefix_72876032 : primes (72876032 : ℤ) = 150969246400611 := by
    calc
      primes (72876032 : ℤ) = primes (72613888 : ℤ) + 1054075815546 := delta_72876032
      _ = (149915170585065 : ℤ) + 1054075815546 := congrArg (· + (1054075815546 : ℤ)) prefix_72613888
      _ = 150969246400611 := rfl
  have prefix_73138176 : primes (73138176 : ℤ) = 152028208997928 := by
    calc
      primes (73138176 : ℤ) = primes (72876032 : ℤ) + 1058962597317 := delta_73138176
      _ = (150969246400611 : ℤ) + 1058962597317 := congrArg (· + (1058962597317 : ℤ)) prefix_72876032
      _ = 152028208997928 := rfl
  have prefix_73400320 : primes (73400320 : ℤ) = 153086809485030 := by
    calc
      primes (73400320 : ℤ) = primes (73138176 : ℤ) + 1058600487102 := delta_73400320
      _ = (152028208997928 : ℤ) + 1058600487102 := congrArg (· + (1058600487102 : ℤ)) prefix_73138176
      _ = 153086809485030 := rfl
  have prefix_73662464 : primes (73662464 : ℤ) = 154151478748423 := by
    calc
      primes (73662464 : ℤ) = primes (73400320 : ℤ) + 1064669263393 := delta_73662464
      _ = (153086809485030 : ℤ) + 1064669263393 := congrArg (· + (1064669263393 : ℤ)) prefix_73400320
      _ = 154151478748423 := rfl
  have prefix_73924608 : primes (73924608 : ℤ) = 155220969763582 := by
    calc
      primes (73924608 : ℤ) = primes (73662464 : ℤ) + 1069491015159 := delta_73924608
      _ = (154151478748423 : ℤ) + 1069491015159 := congrArg (· + (1069491015159 : ℤ)) prefix_73662464
      _ = 155220969763582 := rfl
  have prefix_74186752 : primes (74186752 : ℤ) = 156284336874767 := by
    calc
      primes (74186752 : ℤ) = primes (73924608 : ℤ) + 1063367111185 := delta_74186752
      _ = (155220969763582 : ℤ) + 1063367111185 := congrArg (· + (1063367111185 : ℤ)) prefix_73924608
      _ = 156284336874767 := rfl
  have prefix_74448896 : primes (74448896 : ℤ) = 157360018181233 := by
    calc
      primes (74448896 : ℤ) = primes (74186752 : ℤ) + 1075681306466 := delta_74448896
      _ = (156284336874767 : ℤ) + 1075681306466 := congrArg (· + (1075681306466 : ℤ)) prefix_74186752
      _ = 157360018181233 := rfl
  have prefix_74711040 : primes (74711040 : ℤ) = 158433376199435 := by
    calc
      primes (74711040 : ℤ) = primes (74448896 : ℤ) + 1073358018202 := delta_74711040
      _ = (157360018181233 : ℤ) + 1073358018202 := congrArg (· + (1073358018202 : ℤ)) prefix_74448896
      _ = 158433376199435 := rfl
  have prefix_74973184 : primes (74973184 : ℤ) = 159518883782161 := by
    calc
      primes (74973184 : ℤ) = primes (74711040 : ℤ) + 1085507582726 := delta_74973184
      _ = (158433376199435 : ℤ) + 1085507582726 := congrArg (· + (1085507582726 : ℤ)) prefix_74711040
      _ = 159518883782161 := rfl
  have prefix_75235328 : primes (75235328 : ℤ) = 160606327554398 := by
    calc
      primes (75235328 : ℤ) = primes (74973184 : ℤ) + 1087443772237 := delta_75235328
      _ = (159518883782161 : ℤ) + 1087443772237 := congrArg (· + (1087443772237 : ℤ)) prefix_74973184
      _ = 160606327554398 := rfl
  have prefix_75497472 : primes (75497472 : ℤ) = 161699063193627 := by
    calc
      primes (75497472 : ℤ) = primes (75235328 : ℤ) + 1092735639229 := delta_75497472
      _ = (160606327554398 : ℤ) + 1092735639229 := congrArg (· + (1092735639229 : ℤ)) prefix_75235328
      _ = 161699063193627 := rfl
  have prefix_75759616 : primes (75759616 : ℤ) = 162791442383873 := by
    calc
      primes (75759616 : ℤ) = primes (75497472 : ℤ) + 1092379190246 := delta_75759616
      _ = (161699063193627 : ℤ) + 1092379190246 := congrArg (· + (1092379190246 : ℤ)) prefix_75497472
      _ = 162791442383873 := rfl
  have prefix_76021760 : primes (76021760 : ℤ) = 163896412090693 := by
    calc
      primes (76021760 : ℤ) = primes (75759616 : ℤ) + 1104969706820 := delta_76021760
      _ = (162791442383873 : ℤ) + 1104969706820 := congrArg (· + (1104969706820 : ℤ)) prefix_75759616
      _ = 163896412090693 := rfl
  have prefix_76283904 : primes (76283904 : ℤ) = 164989890019320 := by
    calc
      primes (76283904 : ℤ) = primes (76021760 : ℤ) + 1093477928627 := delta_76283904
      _ = (163896412090693 : ℤ) + 1093477928627 := congrArg (· + (1093477928627 : ℤ)) prefix_76021760
      _ = 164989890019320 := rfl
  have prefix_76546048 : primes (76546048 : ℤ) = 166090190342235 := by
    calc
      primes (76546048 : ℤ) = primes (76283904 : ℤ) + 1100300322915 := delta_76546048
      _ = (164989890019320 : ℤ) + 1100300322915 := congrArg (· + (1100300322915 : ℤ)) prefix_76283904
      _ = 166090190342235 := rfl
  have prefix_76808192 : primes (76808192 : ℤ) = 167189280588531 := by
    calc
      primes (76808192 : ℤ) = primes (76546048 : ℤ) + 1099090246296 := delta_76808192
      _ = (166090190342235 : ℤ) + 1099090246296 := congrArg (· + (1099090246296 : ℤ)) prefix_76546048
      _ = 167189280588531 := rfl
  have prefix_77070336 : primes (77070336 : ℤ) = 168304203683186 := by
    calc
      primes (77070336 : ℤ) = primes (76808192 : ℤ) + 1114923094655 := delta_77070336
      _ = (167189280588531 : ℤ) + 1114923094655 := congrArg (· + (1114923094655 : ℤ)) prefix_76808192
      _ = 168304203683186 := rfl
  have prefix_77332480 : primes (77332480 : ℤ) = 169417673719143 := by
    calc
      primes (77332480 : ℤ) = primes (77070336 : ℤ) + 1113470035957 := delta_77332480
      _ = (168304203683186 : ℤ) + 1113470035957 := congrArg (· + (1113470035957 : ℤ)) prefix_77070336
      _ = 169417673719143 := rfl
  have prefix_77594624 : primes (77594624 : ℤ) = 170536867661903 := by
    calc
      primes (77594624 : ℤ) = primes (77332480 : ℤ) + 1119193942760 := delta_77594624
      _ = (169417673719143 : ℤ) + 1119193942760 := congrArg (· + (1119193942760 : ℤ)) prefix_77332480
      _ = 170536867661903 := rfl
  have prefix_77856768 : primes (77856768 : ℤ) = 171652935550788 := by
    calc
      primes (77856768 : ℤ) = primes (77594624 : ℤ) + 1116067888885 := delta_77856768
      _ = (170536867661903 : ℤ) + 1116067888885 := congrArg (· + (1116067888885 : ℤ)) prefix_77594624
      _ = 171652935550788 := rfl
  have prefix_78118912 : primes (78118912 : ℤ) = 172781571996422 := by
    calc
      primes (78118912 : ℤ) = primes (77856768 : ℤ) + 1128636445634 := delta_78118912
      _ = (171652935550788 : ℤ) + 1128636445634 := congrArg (· + (1128636445634 : ℤ)) prefix_77856768
      _ = 172781571996422 := rfl
  have prefix_78381056 : primes (78381056 : ℤ) = 173905082894670 := by
    calc
      primes (78381056 : ℤ) = primes (78118912 : ℤ) + 1123510898248 := delta_78381056
      _ = (172781571996422 : ℤ) + 1123510898248 := congrArg (· + (1123510898248 : ℤ)) prefix_78118912
      _ = 173905082894670 := rfl
  have prefix_78643200 : primes (78643200 : ℤ) = 175033148200740 := by
    calc
      primes (78643200 : ℤ) = primes (78381056 : ℤ) + 1128065306070 := delta_78643200
      _ = (173905082894670 : ℤ) + 1128065306070 := congrArg (· + (1128065306070 : ℤ)) prefix_78381056
      _ = 175033148200740 := rfl
  have prefix_78905344 : primes (78905344 : ℤ) = 176169381946156 := by
    calc
      primes (78905344 : ℤ) = primes (78643200 : ℤ) + 1136233745416 := delta_78905344
      _ = (175033148200740 : ℤ) + 1136233745416 := congrArg (· + (1136233745416 : ℤ)) prefix_78643200
      _ = 176169381946156 := rfl
  have prefix_79167488 : primes (79167488 : ℤ) = 177309719998410 := by
    calc
      primes (79167488 : ℤ) = primes (78905344 : ℤ) + 1140338052254 := delta_79167488
      _ = (176169381946156 : ℤ) + 1140338052254 := congrArg (· + (1140338052254 : ℤ)) prefix_78905344
      _ = 177309719998410 := rfl
  have prefix_79429632 : primes (79429632 : ℤ) = 178453688639172 := by
    calc
      primes (79429632 : ℤ) = primes (79167488 : ℤ) + 1143968640762 := delta_79429632
      _ = (177309719998410 : ℤ) + 1143968640762 := congrArg (· + (1143968640762 : ℤ)) prefix_79167488
      _ = 178453688639172 := rfl
  have prefix_79691776 : primes (79691776 : ℤ) = 179597535051213 := by
    calc
      primes (79691776 : ℤ) = primes (79429632 : ℤ) + 1143846412041 := delta_79691776
      _ = (178453688639172 : ℤ) + 1143846412041 := congrArg (· + (1143846412041 : ℤ)) prefix_79429632
      _ = 179597535051213 := rfl
  have prefix_79953920 : primes (79953920 : ℤ) = 180748103855815 := by
    calc
      primes (79953920 : ℤ) = primes (79691776 : ℤ) + 1150568804602 := delta_79953920
      _ = (179597535051213 : ℤ) + 1150568804602 := congrArg (· + (1150568804602 : ℤ)) prefix_79691776
      _ = 180748103855815 := rfl
  have prefix_80216064 : primes (80216064 : ℤ) = 181892681700997 := by
    calc
      primes (80216064 : ℤ) = primes (79953920 : ℤ) + 1144577845182 := delta_80216064
      _ = (180748103855815 : ℤ) + 1144577845182 := congrArg (· + (1144577845182 : ℤ)) prefix_79953920
      _ = 181892681700997 := rfl
  exact prefix_80216064

#print axioms endpoint

end OMA.S_mo_212985.BitSieve.Certified.Aggregate234FirstPart001
