import SomaDaMascaraPrima
import TabelaParaSomasAgregadas

namespace OMA.S_mo_212985.BitSieve.Certified.Aggregate234FirstPart002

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

private theorem delta_80478208 : primes (80478208 : ℤ) = primes (80216064 : ℤ) + 1165752560481 :=
  aggregate_segment (a := 80216064) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (80216064+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (80216064+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_80740352 : primes (80740352 : ℤ) = primes (80478208 : ℤ) + 1157389806332 :=
  aggregate_segment (a := 80478208) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (80478208+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (80478208+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_81002496 : primes (81002496 : ℤ) = primes (80740352 : ℤ) + 1171661988570 :=
  aggregate_segment (a := 80740352) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (80740352+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (80740352+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_81264640 : primes (81264640 : ℤ) = primes (81002496 : ℤ) + 1178780796645 :=
  aggregate_segment (a := 81002496) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (81002496+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (81002496+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_81526784 : primes (81526784 : ℤ) = primes (81264640 : ℤ) + 1169739926547 :=
  aggregate_segment (a := 81264640) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (81264640+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (81264640+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_81788928 : primes (81788928 : ℤ) = primes (81526784 : ℤ) + 1172196466327 :=
  aggregate_segment (a := 81526784) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (81526784+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (81526784+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_82051072 : primes (82051072 : ℤ) = primes (81788928 : ℤ) + 1183420117108 :=
  aggregate_segment (a := 81788928) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (81788928+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (81788928+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_82313216 : primes (82313216 : ℤ) = primes (82051072 : ℤ) + 1173143347443 :=
  aggregate_segment (a := 82051072) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (82051072+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (82051072+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_82575360 : primes (82575360 : ℤ) = primes (82313216 : ℤ) + 1187938605499 :=
  aggregate_segment (a := 82313216) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (82313216+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (82313216+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_82837504 : primes (82837504 : ℤ) = primes (82575360 : ℤ) + 1194615985900 :=
  aggregate_segment (a := 82575360) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (82575360+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (82575360+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_83099648 : primes (83099648 : ℤ) = primes (82837504 : ℤ) + 1191254761606 :=
  aggregate_segment (a := 82837504) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (82837504+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (82837504+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_83361792 : primes (83361792 : ℤ) = primes (83099648 : ℤ) + 1189701509262 :=
  aggregate_segment (a := 83099648) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (83099648+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (83099648+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_83623936 : primes (83623936 : ℤ) = primes (83361792 : ℤ) + 1201464987516 :=
  aggregate_segment (a := 83361792) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (83361792+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (83361792+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_83886080 : primes (83886080 : ℤ) = primes (83623936 : ℤ) + 1204910725826 :=
  aggregate_segment (a := 83623936) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (83623936+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (83623936+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_84148224 : primes (84148224 : ℤ) = primes (83886080 : ℤ) + 1206810834948 :=
  aggregate_segment (a := 83886080) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (83886080+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (83886080+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_84410368 : primes (84410368 : ℤ) = primes (84148224 : ℤ) + 1205111229327 :=
  aggregate_segment (a := 84148224) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (84148224+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (84148224+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_84672512 : primes (84672512 : ℤ) = primes (84410368 : ℤ) + 1213160262160 :=
  aggregate_segment (a := 84410368) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (84410368+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (84410368+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_84934656 : primes (84934656 : ℤ) = primes (84672512 : ℤ) + 1212343812264 :=
  aggregate_segment (a := 84672512) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (84672512+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (84672512+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_85196800 : primes (85196800 : ℤ) = primes (84934656 : ℤ) + 1218562521089 :=
  aggregate_segment (a := 84934656) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (84934656+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (84934656+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_85458944 : primes (85458944 : ℤ) = primes (85196800 : ℤ) + 1230687119975 :=
  aggregate_segment (a := 85196800) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (85196800+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (85196800+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_85721088 : primes (85721088 : ℤ) = primes (85458944 : ℤ) + 1224958402378 :=
  aggregate_segment (a := 85458944) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (85458944+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (85458944+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_85983232 : primes (85983232 : ℤ) = primes (85721088 : ℤ) + 1235323157573 :=
  aggregate_segment (a := 85721088) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (85721088+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (85721088+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_86245376 : primes (86245376 : ℤ) = primes (85983232 : ℤ) + 1231860638695 :=
  aggregate_segment (a := 85983232) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (85983232+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (85983232+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_86507520 : primes (86507520 : ℤ) = primes (86245376 : ℤ) + 1241575196618 :=
  aggregate_segment (a := 86245376) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (86245376+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (86245376+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_86769664 : primes (86769664 : ℤ) = primes (86507520 : ℤ) + 1243519164717 :=
  aggregate_segment (a := 86507520) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (86507520+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (86507520+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_87031808 : primes (87031808 : ℤ) = primes (86769664 : ℤ) + 1248244137880 :=
  aggregate_segment (a := 86769664) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (86769664+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (86769664+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_87293952 : primes (87293952 : ℤ) = primes (87031808 : ℤ) + 1249834311595 :=
  aggregate_segment (a := 87031808) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (87031808+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (87031808+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_87556096 : primes (87556096 : ℤ) = primes (87293952 : ℤ) + 1247563777136 :=
  aggregate_segment (a := 87293952) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (87293952+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (87293952+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_87818240 : primes (87818240 : ℤ) = primes (87556096 : ℤ) + 1252612040551 :=
  aggregate_segment (a := 87556096) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (87556096+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (87556096+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_88080384 : primes (88080384 : ℤ) = primes (87818240 : ℤ) + 1268585496622 :=
  aggregate_segment (a := 87818240) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (87818240+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (87818240+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_88342528 : primes (88342528 : ℤ) = primes (88080384 : ℤ) + 1269277318745 :=
  aggregate_segment (a := 88080384) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (88080384+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (88080384+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_88604672 : primes (88604672 : ℤ) = primes (88342528 : ℤ) + 1255524418417 :=
  aggregate_segment (a := 88342528) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (88342528+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (88342528+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_88866816 : primes (88866816 : ℤ) = primes (88604672 : ℤ) + 1276108558141 :=
  aggregate_segment (a := 88604672) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (88604672+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (88604672+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_89128960 : primes (89128960 : ℤ) = primes (88866816 : ℤ) + 1276760165106 :=
  aggregate_segment (a := 88866816) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (88866816+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (88866816+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_89391104 : primes (89391104 : ℤ) = primes (89128960 : ℤ) + 1277837581254 :=
  aggregate_segment (a := 89128960) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (89128960+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (89128960+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_89653248 : primes (89653248 : ℤ) = primes (89391104 : ℤ) + 1273985595993 :=
  aggregate_segment (a := 89391104) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (89391104+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (89391104+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_89915392 : primes (89915392 : ℤ) = primes (89653248 : ℤ) + 1277278844840 :=
  aggregate_segment (a := 89653248) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (89653248+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (89653248+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_90177536 : primes (90177536 : ℤ) = primes (89915392 : ℤ) + 1294695302330 :=
  aggregate_segment (a := 89915392) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (89915392+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (89915392+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_90439680 : primes (90439680 : ℤ) = primes (90177536 : ℤ) + 1293757303020 :=
  aggregate_segment (a := 90177536) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (90177536+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (90177536+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_90701824 : primes (90701824 : ℤ) = primes (90439680 : ℤ) + 1295970368673 :=
  aggregate_segment (a := 90439680) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (90439680+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (90439680+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_90963968 : primes (90963968 : ℤ) = primes (90701824 : ℤ) + 1305909745097 :=
  aggregate_segment (a := 90701824) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (90701824+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (90701824+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_91226112 : primes (91226112 : ℤ) = primes (90963968 : ℤ) + 1301577530392 :=
  aggregate_segment (a := 90963968) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (90963968+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (90963968+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_91488256 : primes (91488256 : ℤ) = primes (91226112 : ℤ) + 1305945564551 :=
  aggregate_segment (a := 91226112) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (91226112+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (91226112+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_91750400 : primes (91750400 : ℤ) = primes (91488256 : ℤ) + 1314740668682 :=
  aggregate_segment (a := 91488256) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (91488256+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (91488256+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_92012544 : primes (92012544 : ℤ) = primes (91750400 : ℤ) + 1308216923182 :=
  aggregate_segment (a := 91750400) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (91750400+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (91750400+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_92274688 : primes (92274688 : ℤ) = primes (92012544 : ℤ) + 1315533622411 :=
  aggregate_segment (a := 92012544) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (92012544+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (92012544+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_92536832 : primes (92536832 : ℤ) = primes (92274688 : ℤ) + 1315673714128 :=
  aggregate_segment (a := 92274688) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (92274688+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (92274688+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_92798976 : primes (92798976 : ℤ) = primes (92536832 : ℤ) + 1329597231222 :=
  aggregate_segment (a := 92536832) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (92536832+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (92536832+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_93061120 : primes (93061120 : ℤ) = primes (92798976 : ℤ) + 1318666655794 :=
  aggregate_segment (a := 92798976) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (92798976+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (92798976+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_93323264 : primes (93323264 : ℤ) = primes (93061120 : ℤ) + 1330035799658 :=
  aggregate_segment (a := 93061120) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (93061120+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (93061120+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_93585408 : primes (93585408 : ℤ) = primes (93323264 : ℤ) + 1337884257690 :=
  aggregate_segment (a := 93323264) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (93323264+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (93323264+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

theorem endpoint (anchor : primes (80216064 : ℤ) = 181892681700997) : primes (93585408 : ℤ) = 245440382558913 := by
  have prefix_80478208 : primes (80478208 : ℤ) = 183058434261478 := by
    calc
      primes (80478208 : ℤ) = primes (80216064 : ℤ) + 1165752560481 := delta_80478208
      _ = (181892681700997 : ℤ) + 1165752560481 := congrArg (· + (1165752560481 : ℤ)) anchor
      _ = 183058434261478 := rfl
  have prefix_80740352 : primes (80740352 : ℤ) = 184215824067810 := by
    calc
      primes (80740352 : ℤ) = primes (80478208 : ℤ) + 1157389806332 := delta_80740352
      _ = (183058434261478 : ℤ) + 1157389806332 := congrArg (· + (1157389806332 : ℤ)) prefix_80478208
      _ = 184215824067810 := rfl
  have prefix_81002496 : primes (81002496 : ℤ) = 185387486056380 := by
    calc
      primes (81002496 : ℤ) = primes (80740352 : ℤ) + 1171661988570 := delta_81002496
      _ = (184215824067810 : ℤ) + 1171661988570 := congrArg (· + (1171661988570 : ℤ)) prefix_80740352
      _ = 185387486056380 := rfl
  have prefix_81264640 : primes (81264640 : ℤ) = 186566266853025 := by
    calc
      primes (81264640 : ℤ) = primes (81002496 : ℤ) + 1178780796645 := delta_81264640
      _ = (185387486056380 : ℤ) + 1178780796645 := congrArg (· + (1178780796645 : ℤ)) prefix_81002496
      _ = 186566266853025 := rfl
  have prefix_81526784 : primes (81526784 : ℤ) = 187736006779572 := by
    calc
      primes (81526784 : ℤ) = primes (81264640 : ℤ) + 1169739926547 := delta_81526784
      _ = (186566266853025 : ℤ) + 1169739926547 := congrArg (· + (1169739926547 : ℤ)) prefix_81264640
      _ = 187736006779572 := rfl
  have prefix_81788928 : primes (81788928 : ℤ) = 188908203245899 := by
    calc
      primes (81788928 : ℤ) = primes (81526784 : ℤ) + 1172196466327 := delta_81788928
      _ = (187736006779572 : ℤ) + 1172196466327 := congrArg (· + (1172196466327 : ℤ)) prefix_81526784
      _ = 188908203245899 := rfl
  have prefix_82051072 : primes (82051072 : ℤ) = 190091623363007 := by
    calc
      primes (82051072 : ℤ) = primes (81788928 : ℤ) + 1183420117108 := delta_82051072
      _ = (188908203245899 : ℤ) + 1183420117108 := congrArg (· + (1183420117108 : ℤ)) prefix_81788928
      _ = 190091623363007 := rfl
  have prefix_82313216 : primes (82313216 : ℤ) = 191264766710450 := by
    calc
      primes (82313216 : ℤ) = primes (82051072 : ℤ) + 1173143347443 := delta_82313216
      _ = (190091623363007 : ℤ) + 1173143347443 := congrArg (· + (1173143347443 : ℤ)) prefix_82051072
      _ = 191264766710450 := rfl
  have prefix_82575360 : primes (82575360 : ℤ) = 192452705315949 := by
    calc
      primes (82575360 : ℤ) = primes (82313216 : ℤ) + 1187938605499 := delta_82575360
      _ = (191264766710450 : ℤ) + 1187938605499 := congrArg (· + (1187938605499 : ℤ)) prefix_82313216
      _ = 192452705315949 := rfl
  have prefix_82837504 : primes (82837504 : ℤ) = 193647321301849 := by
    calc
      primes (82837504 : ℤ) = primes (82575360 : ℤ) + 1194615985900 := delta_82837504
      _ = (192452705315949 : ℤ) + 1194615985900 := congrArg (· + (1194615985900 : ℤ)) prefix_82575360
      _ = 193647321301849 := rfl
  have prefix_83099648 : primes (83099648 : ℤ) = 194838576063455 := by
    calc
      primes (83099648 : ℤ) = primes (82837504 : ℤ) + 1191254761606 := delta_83099648
      _ = (193647321301849 : ℤ) + 1191254761606 := congrArg (· + (1191254761606 : ℤ)) prefix_82837504
      _ = 194838576063455 := rfl
  have prefix_83361792 : primes (83361792 : ℤ) = 196028277572717 := by
    calc
      primes (83361792 : ℤ) = primes (83099648 : ℤ) + 1189701509262 := delta_83361792
      _ = (194838576063455 : ℤ) + 1189701509262 := congrArg (· + (1189701509262 : ℤ)) prefix_83099648
      _ = 196028277572717 := rfl
  have prefix_83623936 : primes (83623936 : ℤ) = 197229742560233 := by
    calc
      primes (83623936 : ℤ) = primes (83361792 : ℤ) + 1201464987516 := delta_83623936
      _ = (196028277572717 : ℤ) + 1201464987516 := congrArg (· + (1201464987516 : ℤ)) prefix_83361792
      _ = 197229742560233 := rfl
  have prefix_83886080 : primes (83886080 : ℤ) = 198434653286059 := by
    calc
      primes (83886080 : ℤ) = primes (83623936 : ℤ) + 1204910725826 := delta_83886080
      _ = (197229742560233 : ℤ) + 1204910725826 := congrArg (· + (1204910725826 : ℤ)) prefix_83623936
      _ = 198434653286059 := rfl
  have prefix_84148224 : primes (84148224 : ℤ) = 199641464121007 := by
    calc
      primes (84148224 : ℤ) = primes (83886080 : ℤ) + 1206810834948 := delta_84148224
      _ = (198434653286059 : ℤ) + 1206810834948 := congrArg (· + (1206810834948 : ℤ)) prefix_83886080
      _ = 199641464121007 := rfl
  have prefix_84410368 : primes (84410368 : ℤ) = 200846575350334 := by
    calc
      primes (84410368 : ℤ) = primes (84148224 : ℤ) + 1205111229327 := delta_84410368
      _ = (199641464121007 : ℤ) + 1205111229327 := congrArg (· + (1205111229327 : ℤ)) prefix_84148224
      _ = 200846575350334 := rfl
  have prefix_84672512 : primes (84672512 : ℤ) = 202059735612494 := by
    calc
      primes (84672512 : ℤ) = primes (84410368 : ℤ) + 1213160262160 := delta_84672512
      _ = (200846575350334 : ℤ) + 1213160262160 := congrArg (· + (1213160262160 : ℤ)) prefix_84410368
      _ = 202059735612494 := rfl
  have prefix_84934656 : primes (84934656 : ℤ) = 203272079424758 := by
    calc
      primes (84934656 : ℤ) = primes (84672512 : ℤ) + 1212343812264 := delta_84934656
      _ = (202059735612494 : ℤ) + 1212343812264 := congrArg (· + (1212343812264 : ℤ)) prefix_84672512
      _ = 203272079424758 := rfl
  have prefix_85196800 : primes (85196800 : ℤ) = 204490641945847 := by
    calc
      primes (85196800 : ℤ) = primes (84934656 : ℤ) + 1218562521089 := delta_85196800
      _ = (203272079424758 : ℤ) + 1218562521089 := congrArg (· + (1218562521089 : ℤ)) prefix_84934656
      _ = 204490641945847 := rfl
  have prefix_85458944 : primes (85458944 : ℤ) = 205721329065822 := by
    calc
      primes (85458944 : ℤ) = primes (85196800 : ℤ) + 1230687119975 := delta_85458944
      _ = (204490641945847 : ℤ) + 1230687119975 := congrArg (· + (1230687119975 : ℤ)) prefix_85196800
      _ = 205721329065822 := rfl
  have prefix_85721088 : primes (85721088 : ℤ) = 206946287468200 := by
    calc
      primes (85721088 : ℤ) = primes (85458944 : ℤ) + 1224958402378 := delta_85721088
      _ = (205721329065822 : ℤ) + 1224958402378 := congrArg (· + (1224958402378 : ℤ)) prefix_85458944
      _ = 206946287468200 := rfl
  have prefix_85983232 : primes (85983232 : ℤ) = 208181610625773 := by
    calc
      primes (85983232 : ℤ) = primes (85721088 : ℤ) + 1235323157573 := delta_85983232
      _ = (206946287468200 : ℤ) + 1235323157573 := congrArg (· + (1235323157573 : ℤ)) prefix_85721088
      _ = 208181610625773 := rfl
  have prefix_86245376 : primes (86245376 : ℤ) = 209413471264468 := by
    calc
      primes (86245376 : ℤ) = primes (85983232 : ℤ) + 1231860638695 := delta_86245376
      _ = (208181610625773 : ℤ) + 1231860638695 := congrArg (· + (1231860638695 : ℤ)) prefix_85983232
      _ = 209413471264468 := rfl
  have prefix_86507520 : primes (86507520 : ℤ) = 210655046461086 := by
    calc
      primes (86507520 : ℤ) = primes (86245376 : ℤ) + 1241575196618 := delta_86507520
      _ = (209413471264468 : ℤ) + 1241575196618 := congrArg (· + (1241575196618 : ℤ)) prefix_86245376
      _ = 210655046461086 := rfl
  have prefix_86769664 : primes (86769664 : ℤ) = 211898565625803 := by
    calc
      primes (86769664 : ℤ) = primes (86507520 : ℤ) + 1243519164717 := delta_86769664
      _ = (210655046461086 : ℤ) + 1243519164717 := congrArg (· + (1243519164717 : ℤ)) prefix_86507520
      _ = 211898565625803 := rfl
  have prefix_87031808 : primes (87031808 : ℤ) = 213146809763683 := by
    calc
      primes (87031808 : ℤ) = primes (86769664 : ℤ) + 1248244137880 := delta_87031808
      _ = (211898565625803 : ℤ) + 1248244137880 := congrArg (· + (1248244137880 : ℤ)) prefix_86769664
      _ = 213146809763683 := rfl
  have prefix_87293952 : primes (87293952 : ℤ) = 214396644075278 := by
    calc
      primes (87293952 : ℤ) = primes (87031808 : ℤ) + 1249834311595 := delta_87293952
      _ = (213146809763683 : ℤ) + 1249834311595 := congrArg (· + (1249834311595 : ℤ)) prefix_87031808
      _ = 214396644075278 := rfl
  have prefix_87556096 : primes (87556096 : ℤ) = 215644207852414 := by
    calc
      primes (87556096 : ℤ) = primes (87293952 : ℤ) + 1247563777136 := delta_87556096
      _ = (214396644075278 : ℤ) + 1247563777136 := congrArg (· + (1247563777136 : ℤ)) prefix_87293952
      _ = 215644207852414 := rfl
  have prefix_87818240 : primes (87818240 : ℤ) = 216896819892965 := by
    calc
      primes (87818240 : ℤ) = primes (87556096 : ℤ) + 1252612040551 := delta_87818240
      _ = (215644207852414 : ℤ) + 1252612040551 := congrArg (· + (1252612040551 : ℤ)) prefix_87556096
      _ = 216896819892965 := rfl
  have prefix_88080384 : primes (88080384 : ℤ) = 218165405389587 := by
    calc
      primes (88080384 : ℤ) = primes (87818240 : ℤ) + 1268585496622 := delta_88080384
      _ = (216896819892965 : ℤ) + 1268585496622 := congrArg (· + (1268585496622 : ℤ)) prefix_87818240
      _ = 218165405389587 := rfl
  have prefix_88342528 : primes (88342528 : ℤ) = 219434682708332 := by
    calc
      primes (88342528 : ℤ) = primes (88080384 : ℤ) + 1269277318745 := delta_88342528
      _ = (218165405389587 : ℤ) + 1269277318745 := congrArg (· + (1269277318745 : ℤ)) prefix_88080384
      _ = 219434682708332 := rfl
  have prefix_88604672 : primes (88604672 : ℤ) = 220690207126749 := by
    calc
      primes (88604672 : ℤ) = primes (88342528 : ℤ) + 1255524418417 := delta_88604672
      _ = (219434682708332 : ℤ) + 1255524418417 := congrArg (· + (1255524418417 : ℤ)) prefix_88342528
      _ = 220690207126749 := rfl
  have prefix_88866816 : primes (88866816 : ℤ) = 221966315684890 := by
    calc
      primes (88866816 : ℤ) = primes (88604672 : ℤ) + 1276108558141 := delta_88866816
      _ = (220690207126749 : ℤ) + 1276108558141 := congrArg (· + (1276108558141 : ℤ)) prefix_88604672
      _ = 221966315684890 := rfl
  have prefix_89128960 : primes (89128960 : ℤ) = 223243075849996 := by
    calc
      primes (89128960 : ℤ) = primes (88866816 : ℤ) + 1276760165106 := delta_89128960
      _ = (221966315684890 : ℤ) + 1276760165106 := congrArg (· + (1276760165106 : ℤ)) prefix_88866816
      _ = 223243075849996 := rfl
  have prefix_89391104 : primes (89391104 : ℤ) = 224520913431250 := by
    calc
      primes (89391104 : ℤ) = primes (89128960 : ℤ) + 1277837581254 := delta_89391104
      _ = (223243075849996 : ℤ) + 1277837581254 := congrArg (· + (1277837581254 : ℤ)) prefix_89128960
      _ = 224520913431250 := rfl
  have prefix_89653248 : primes (89653248 : ℤ) = 225794899027243 := by
    calc
      primes (89653248 : ℤ) = primes (89391104 : ℤ) + 1273985595993 := delta_89653248
      _ = (224520913431250 : ℤ) + 1273985595993 := congrArg (· + (1273985595993 : ℤ)) prefix_89391104
      _ = 225794899027243 := rfl
  have prefix_89915392 : primes (89915392 : ℤ) = 227072177872083 := by
    calc
      primes (89915392 : ℤ) = primes (89653248 : ℤ) + 1277278844840 := delta_89915392
      _ = (225794899027243 : ℤ) + 1277278844840 := congrArg (· + (1277278844840 : ℤ)) prefix_89653248
      _ = 227072177872083 := rfl
  have prefix_90177536 : primes (90177536 : ℤ) = 228366873174413 := by
    calc
      primes (90177536 : ℤ) = primes (89915392 : ℤ) + 1294695302330 := delta_90177536
      _ = (227072177872083 : ℤ) + 1294695302330 := congrArg (· + (1294695302330 : ℤ)) prefix_89915392
      _ = 228366873174413 := rfl
  have prefix_90439680 : primes (90439680 : ℤ) = 229660630477433 := by
    calc
      primes (90439680 : ℤ) = primes (90177536 : ℤ) + 1293757303020 := delta_90439680
      _ = (228366873174413 : ℤ) + 1293757303020 := congrArg (· + (1293757303020 : ℤ)) prefix_90177536
      _ = 229660630477433 := rfl
  have prefix_90701824 : primes (90701824 : ℤ) = 230956600846106 := by
    calc
      primes (90701824 : ℤ) = primes (90439680 : ℤ) + 1295970368673 := delta_90701824
      _ = (229660630477433 : ℤ) + 1295970368673 := congrArg (· + (1295970368673 : ℤ)) prefix_90439680
      _ = 230956600846106 := rfl
  have prefix_90963968 : primes (90963968 : ℤ) = 232262510591203 := by
    calc
      primes (90963968 : ℤ) = primes (90701824 : ℤ) + 1305909745097 := delta_90963968
      _ = (230956600846106 : ℤ) + 1305909745097 := congrArg (· + (1305909745097 : ℤ)) prefix_90701824
      _ = 232262510591203 := rfl
  have prefix_91226112 : primes (91226112 : ℤ) = 233564088121595 := by
    calc
      primes (91226112 : ℤ) = primes (90963968 : ℤ) + 1301577530392 := delta_91226112
      _ = (232262510591203 : ℤ) + 1301577530392 := congrArg (· + (1301577530392 : ℤ)) prefix_90963968
      _ = 233564088121595 := rfl
  have prefix_91488256 : primes (91488256 : ℤ) = 234870033686146 := by
    calc
      primes (91488256 : ℤ) = primes (91226112 : ℤ) + 1305945564551 := delta_91488256
      _ = (233564088121595 : ℤ) + 1305945564551 := congrArg (· + (1305945564551 : ℤ)) prefix_91226112
      _ = 234870033686146 := rfl
  have prefix_91750400 : primes (91750400 : ℤ) = 236184774354828 := by
    calc
      primes (91750400 : ℤ) = primes (91488256 : ℤ) + 1314740668682 := delta_91750400
      _ = (234870033686146 : ℤ) + 1314740668682 := congrArg (· + (1314740668682 : ℤ)) prefix_91488256
      _ = 236184774354828 := rfl
  have prefix_92012544 : primes (92012544 : ℤ) = 237492991278010 := by
    calc
      primes (92012544 : ℤ) = primes (91750400 : ℤ) + 1308216923182 := delta_92012544
      _ = (236184774354828 : ℤ) + 1308216923182 := congrArg (· + (1308216923182 : ℤ)) prefix_91750400
      _ = 237492991278010 := rfl
  have prefix_92274688 : primes (92274688 : ℤ) = 238808524900421 := by
    calc
      primes (92274688 : ℤ) = primes (92012544 : ℤ) + 1315533622411 := delta_92274688
      _ = (237492991278010 : ℤ) + 1315533622411 := congrArg (· + (1315533622411 : ℤ)) prefix_92012544
      _ = 238808524900421 := rfl
  have prefix_92536832 : primes (92536832 : ℤ) = 240124198614549 := by
    calc
      primes (92536832 : ℤ) = primes (92274688 : ℤ) + 1315673714128 := delta_92536832
      _ = (238808524900421 : ℤ) + 1315673714128 := congrArg (· + (1315673714128 : ℤ)) prefix_92274688
      _ = 240124198614549 := rfl
  have prefix_92798976 : primes (92798976 : ℤ) = 241453795845771 := by
    calc
      primes (92798976 : ℤ) = primes (92536832 : ℤ) + 1329597231222 := delta_92798976
      _ = (240124198614549 : ℤ) + 1329597231222 := congrArg (· + (1329597231222 : ℤ)) prefix_92536832
      _ = 241453795845771 := rfl
  have prefix_93061120 : primes (93061120 : ℤ) = 242772462501565 := by
    calc
      primes (93061120 : ℤ) = primes (92798976 : ℤ) + 1318666655794 := delta_93061120
      _ = (241453795845771 : ℤ) + 1318666655794 := congrArg (· + (1318666655794 : ℤ)) prefix_92798976
      _ = 242772462501565 := rfl
  have prefix_93323264 : primes (93323264 : ℤ) = 244102498301223 := by
    calc
      primes (93323264 : ℤ) = primes (93061120 : ℤ) + 1330035799658 := delta_93323264
      _ = (242772462501565 : ℤ) + 1330035799658 := congrArg (· + (1330035799658 : ℤ)) prefix_93061120
      _ = 244102498301223 := rfl
  have prefix_93585408 : primes (93585408 : ℤ) = 245440382558913 := by
    calc
      primes (93585408 : ℤ) = primes (93323264 : ℤ) + 1337884257690 := delta_93585408
      _ = (244102498301223 : ℤ) + 1337884257690 := congrArg (· + (1337884257690 : ℤ)) prefix_93323264
      _ = 245440382558913 := rfl
  exact prefix_93585408

#print axioms endpoint

end OMA.S_mo_212985.BitSieve.Certified.Aggregate234FirstPart002
