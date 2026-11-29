import SomaDaMascaraPrima
import TabelaParaSomasAgregadas

namespace OMA.S_mo_212985.BitSieve.Certified.Aggregate240SecondPart006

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

private theorem delta_233852351 : primes (233852351 : ℤ) = primes (233590207 : ℤ) + 3154997763907 :=
  aggregate_segment (a := 233590207) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (233590207+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (233590207+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_234114495 : primes (234114495 : ℤ) = primes (233852351 : ℤ) + 3170480359720 :=
  aggregate_segment (a := 233852351) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (233852351+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (233852351+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_234376639 : primes (234376639 : ℤ) = primes (234114495 : ℤ) + 3182921154350 :=
  aggregate_segment (a := 234114495) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (234114495+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (234114495+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_234638783 : primes (234638783 : ℤ) = primes (234376639 : ℤ) + 3191884132101 :=
  aggregate_segment (a := 234376639) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (234376639+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (234376639+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_234900927 : primes (234900927 : ℤ) = primes (234638783 : ℤ) + 3225739689862 :=
  aggregate_segment (a := 234638783) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (234638783+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (234638783+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_235163071 : primes (235163071 : ℤ) = primes (234900927 : ℤ) + 3195495185088 :=
  aggregate_segment (a := 234900927) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (234900927+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (234900927+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_235425215 : primes (235425215 : ℤ) = primes (235163071 : ℤ) + 3215291964061 :=
  aggregate_segment (a := 235163071) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (235163071+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (235163071+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_235687359 : primes (235687359 : ℤ) = primes (235425215 : ℤ) + 3196489553096 :=
  aggregate_segment (a := 235425215) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (235425215+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (235425215+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_235949503 : primes (235949503 : ℤ) = primes (235687359 : ℤ) + 3200532411420 :=
  aggregate_segment (a := 235687359) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (235687359+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (235687359+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_236211647 : primes (236211647 : ℤ) = primes (235949503 : ℤ) + 3232186217525 :=
  aggregate_segment (a := 235949503) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (235949503+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (235949503+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_236473791 : primes (236473791 : ℤ) = primes (236211647 : ℤ) + 3200079749236 :=
  aggregate_segment (a := 236211647) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (236211647+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (236211647+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_236735935 : primes (236735935 : ℤ) = primes (236473791 : ℤ) + 3212856673699 :=
  aggregate_segment (a := 236473791) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (236473791+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (236473791+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_236998079 : primes (236998079 : ℤ) = primes (236735935 : ℤ) + 3244369055635 :=
  aggregate_segment (a := 236735935) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (236735935+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (236735935+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_237260223 : primes (237260223 : ℤ) = primes (236998079 : ℤ) + 3232783466479 :=
  aggregate_segment (a := 236998079) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (236998079+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (236998079+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_237522367 : primes (237522367 : ℤ) = primes (237260223 : ℤ) + 3227575878648 :=
  aggregate_segment (a := 237260223) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (237260223+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (237260223+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_237784511 : primes (237784511 : ℤ) = primes (237522367 : ℤ) + 3235404238222 :=
  aggregate_segment (a := 237522367) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (237522367+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (237522367+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_238046655 : primes (238046655 : ℤ) = primes (237784511 : ℤ) + 3256828481433 :=
  aggregate_segment (a := 237784511) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (237784511+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (237784511+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_238308799 : primes (238308799 : ℤ) = primes (238046655 : ℤ) + 3250408769695 :=
  aggregate_segment (a := 238046655) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (238046655+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (238046655+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_238570943 : primes (238570943 : ℤ) = primes (238308799 : ℤ) + 3244213345546 :=
  aggregate_segment (a := 238308799) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (238308799+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (238308799+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_238833087 : primes (238833087 : ℤ) = primes (238570943 : ℤ) + 3255900418778 :=
  aggregate_segment (a := 238570943) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (238570943+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (238570943+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_239095231 : primes (239095231 : ℤ) = primes (238833087 : ℤ) + 3218847939380 :=
  aggregate_segment (a := 238833087) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (238833087+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (238833087+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_239357375 : primes (239357375 : ℤ) = primes (239095231 : ℤ) + 3235053211101 :=
  aggregate_segment (a := 239095231) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (239095231+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (239095231+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_239619519 : primes (239619519 : ℤ) = primes (239357375 : ℤ) + 3266380360301 :=
  aggregate_segment (a := 239357375) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (239357375+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (239357375+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_239881663 : primes (239881663 : ℤ) = primes (239619519 : ℤ) + 3265645057943 :=
  aggregate_segment (a := 239619519) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (239619519+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (239619519+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_240143807 : primes (240143807 : ℤ) = primes (239881663 : ℤ) + 3254577129298 :=
  aggregate_segment (a := 239881663) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (239881663+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (239881663+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_240405951 : primes (240405951 : ℤ) = primes (240143807 : ℤ) + 3285034137188 :=
  aggregate_segment (a := 240143807) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (240143807+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (240143807+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_240668095 : primes (240668095 : ℤ) = primes (240405951 : ℤ) + 3285490764795 :=
  aggregate_segment (a := 240405951) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (240405951+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (240405951+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_240930239 : primes (240930239 : ℤ) = primes (240668095 : ℤ) + 3279439009069 :=
  aggregate_segment (a := 240668095) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (240668095+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (240668095+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_241192383 : primes (241192383 : ℤ) = primes (240930239 : ℤ) + 3276271325905 :=
  aggregate_segment (a := 240930239) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (240930239+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (240930239+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_241454527 : primes (241454527 : ℤ) = primes (241192383 : ℤ) + 3261250174748 :=
  aggregate_segment (a := 241192383) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (241192383+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (241192383+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_241716671 : primes (241716671 : ℤ) = primes (241454527 : ℤ) + 3265990152169 :=
  aggregate_segment (a := 241454527) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (241454527+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (241454527+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_241978815 : primes (241978815 : ℤ) = primes (241716671 : ℤ) + 3285257260446 :=
  aggregate_segment (a := 241716671) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (241716671+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (241716671+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_242240959 : primes (242240959 : ℤ) = primes (241978815 : ℤ) + 3281314524159 :=
  aggregate_segment (a := 241978815) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (241978815+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (241978815+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_242503103 : primes (242503103 : ℤ) = primes (242240959 : ℤ) + 3280270971714 :=
  aggregate_segment (a := 242240959) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (242240959+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (242240959+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_242765247 : primes (242765247 : ℤ) = primes (242503103 : ℤ) + 3268531251247 :=
  aggregate_segment (a := 242503103) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (242503103+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (242503103+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_243027391 : primes (243027391 : ℤ) = primes (242765247 : ℤ) + 3294402987547 :=
  aggregate_segment (a := 242765247) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (242765247+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (242765247+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_243289535 : primes (243289535 : ℤ) = primes (243027391 : ℤ) + 3320093238430 :=
  aggregate_segment (a := 243027391) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (243027391+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (243027391+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_243551679 : primes (243551679 : ℤ) = primes (243289535 : ℤ) + 3286670902446 :=
  aggregate_segment (a := 243289535) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (243289535+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (243289535+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_243813823 : primes (243813823 : ℤ) = primes (243551679 : ℤ) + 3290687628356 :=
  aggregate_segment (a := 243551679) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (243551679+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (243551679+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_244075967 : primes (244075967 : ℤ) = primes (243813823 : ℤ) + 3299097518722 :=
  aggregate_segment (a := 243813823) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (243813823+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (243813823+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_244338111 : primes (244338111 : ℤ) = primes (244075967 : ℤ) + 3326343858789 :=
  aggregate_segment (a := 244075967) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (244075967+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (244075967+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_244600255 : primes (244600255 : ℤ) = primes (244338111 : ℤ) + 3326984420823 :=
  aggregate_segment (a := 244338111) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (244338111+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (244338111+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_244862399 : primes (244862399 : ℤ) = primes (244600255 : ℤ) + 3365548685050 :=
  aggregate_segment (a := 244600255) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (244600255+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (244600255+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_245124543 : primes (245124543 : ℤ) = primes (244862399 : ℤ) + 3332150367959 :=
  aggregate_segment (a := 244862399) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (244862399+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (244862399+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_245386687 : primes (245386687 : ℤ) = primes (245124543 : ℤ) + 3344795876052 :=
  aggregate_segment (a := 245124543) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (245124543+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (245124543+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_245648639 : primes (245648639 : ℤ) = primes (245386687 : ℤ) + 3322588014009 :=
  aggregate_segment (a := 245386687) (offset := 0) (k := 261952) (depth := 18)
    (macroMask := lowBits (compositeMask (245386687+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (245386687+1) rows) 262144) 261952)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

theorem endpoint (anchor : primes (233590207 : ℤ) = 1454548339886177) : primes (245648639 : ℤ) = 1604393495162324 := by
  have prefix_233852351 : primes (233852351 : ℤ) = 1457703337650084 := by
    calc
      primes (233852351 : ℤ) = primes (233590207 : ℤ) + 3154997763907 := delta_233852351
      _ = (1454548339886177 : ℤ) + 3154997763907 := congrArg (· + (3154997763907 : ℤ)) anchor
      _ = 1457703337650084 := rfl
  have prefix_234114495 : primes (234114495 : ℤ) = 1460873818009804 := by
    calc
      primes (234114495 : ℤ) = primes (233852351 : ℤ) + 3170480359720 := delta_234114495
      _ = (1457703337650084 : ℤ) + 3170480359720 := congrArg (· + (3170480359720 : ℤ)) prefix_233852351
      _ = 1460873818009804 := rfl
  have prefix_234376639 : primes (234376639 : ℤ) = 1464056739164154 := by
    calc
      primes (234376639 : ℤ) = primes (234114495 : ℤ) + 3182921154350 := delta_234376639
      _ = (1460873818009804 : ℤ) + 3182921154350 := congrArg (· + (3182921154350 : ℤ)) prefix_234114495
      _ = 1464056739164154 := rfl
  have prefix_234638783 : primes (234638783 : ℤ) = 1467248623296255 := by
    calc
      primes (234638783 : ℤ) = primes (234376639 : ℤ) + 3191884132101 := delta_234638783
      _ = (1464056739164154 : ℤ) + 3191884132101 := congrArg (· + (3191884132101 : ℤ)) prefix_234376639
      _ = 1467248623296255 := rfl
  have prefix_234900927 : primes (234900927 : ℤ) = 1470474362986117 := by
    calc
      primes (234900927 : ℤ) = primes (234638783 : ℤ) + 3225739689862 := delta_234900927
      _ = (1467248623296255 : ℤ) + 3225739689862 := congrArg (· + (3225739689862 : ℤ)) prefix_234638783
      _ = 1470474362986117 := rfl
  have prefix_235163071 : primes (235163071 : ℤ) = 1473669858171205 := by
    calc
      primes (235163071 : ℤ) = primes (234900927 : ℤ) + 3195495185088 := delta_235163071
      _ = (1470474362986117 : ℤ) + 3195495185088 := congrArg (· + (3195495185088 : ℤ)) prefix_234900927
      _ = 1473669858171205 := rfl
  have prefix_235425215 : primes (235425215 : ℤ) = 1476885150135266 := by
    calc
      primes (235425215 : ℤ) = primes (235163071 : ℤ) + 3215291964061 := delta_235425215
      _ = (1473669858171205 : ℤ) + 3215291964061 := congrArg (· + (3215291964061 : ℤ)) prefix_235163071
      _ = 1476885150135266 := rfl
  have prefix_235687359 : primes (235687359 : ℤ) = 1480081639688362 := by
    calc
      primes (235687359 : ℤ) = primes (235425215 : ℤ) + 3196489553096 := delta_235687359
      _ = (1476885150135266 : ℤ) + 3196489553096 := congrArg (· + (3196489553096 : ℤ)) prefix_235425215
      _ = 1480081639688362 := rfl
  have prefix_235949503 : primes (235949503 : ℤ) = 1483282172099782 := by
    calc
      primes (235949503 : ℤ) = primes (235687359 : ℤ) + 3200532411420 := delta_235949503
      _ = (1480081639688362 : ℤ) + 3200532411420 := congrArg (· + (3200532411420 : ℤ)) prefix_235687359
      _ = 1483282172099782 := rfl
  have prefix_236211647 : primes (236211647 : ℤ) = 1486514358317307 := by
    calc
      primes (236211647 : ℤ) = primes (235949503 : ℤ) + 3232186217525 := delta_236211647
      _ = (1483282172099782 : ℤ) + 3232186217525 := congrArg (· + (3232186217525 : ℤ)) prefix_235949503
      _ = 1486514358317307 := rfl
  have prefix_236473791 : primes (236473791 : ℤ) = 1489714438066543 := by
    calc
      primes (236473791 : ℤ) = primes (236211647 : ℤ) + 3200079749236 := delta_236473791
      _ = (1486514358317307 : ℤ) + 3200079749236 := congrArg (· + (3200079749236 : ℤ)) prefix_236211647
      _ = 1489714438066543 := rfl
  have prefix_236735935 : primes (236735935 : ℤ) = 1492927294740242 := by
    calc
      primes (236735935 : ℤ) = primes (236473791 : ℤ) + 3212856673699 := delta_236735935
      _ = (1489714438066543 : ℤ) + 3212856673699 := congrArg (· + (3212856673699 : ℤ)) prefix_236473791
      _ = 1492927294740242 := rfl
  have prefix_236998079 : primes (236998079 : ℤ) = 1496171663795877 := by
    calc
      primes (236998079 : ℤ) = primes (236735935 : ℤ) + 3244369055635 := delta_236998079
      _ = (1492927294740242 : ℤ) + 3244369055635 := congrArg (· + (3244369055635 : ℤ)) prefix_236735935
      _ = 1496171663795877 := rfl
  have prefix_237260223 : primes (237260223 : ℤ) = 1499404447262356 := by
    calc
      primes (237260223 : ℤ) = primes (236998079 : ℤ) + 3232783466479 := delta_237260223
      _ = (1496171663795877 : ℤ) + 3232783466479 := congrArg (· + (3232783466479 : ℤ)) prefix_236998079
      _ = 1499404447262356 := rfl
  have prefix_237522367 : primes (237522367 : ℤ) = 1502632023141004 := by
    calc
      primes (237522367 : ℤ) = primes (237260223 : ℤ) + 3227575878648 := delta_237522367
      _ = (1499404447262356 : ℤ) + 3227575878648 := congrArg (· + (3227575878648 : ℤ)) prefix_237260223
      _ = 1502632023141004 := rfl
  have prefix_237784511 : primes (237784511 : ℤ) = 1505867427379226 := by
    calc
      primes (237784511 : ℤ) = primes (237522367 : ℤ) + 3235404238222 := delta_237784511
      _ = (1502632023141004 : ℤ) + 3235404238222 := congrArg (· + (3235404238222 : ℤ)) prefix_237522367
      _ = 1505867427379226 := rfl
  have prefix_238046655 : primes (238046655 : ℤ) = 1509124255860659 := by
    calc
      primes (238046655 : ℤ) = primes (237784511 : ℤ) + 3256828481433 := delta_238046655
      _ = (1505867427379226 : ℤ) + 3256828481433 := congrArg (· + (3256828481433 : ℤ)) prefix_237784511
      _ = 1509124255860659 := rfl
  have prefix_238308799 : primes (238308799 : ℤ) = 1512374664630354 := by
    calc
      primes (238308799 : ℤ) = primes (238046655 : ℤ) + 3250408769695 := delta_238308799
      _ = (1509124255860659 : ℤ) + 3250408769695 := congrArg (· + (3250408769695 : ℤ)) prefix_238046655
      _ = 1512374664630354 := rfl
  have prefix_238570943 : primes (238570943 : ℤ) = 1515618877975900 := by
    calc
      primes (238570943 : ℤ) = primes (238308799 : ℤ) + 3244213345546 := delta_238570943
      _ = (1512374664630354 : ℤ) + 3244213345546 := congrArg (· + (3244213345546 : ℤ)) prefix_238308799
      _ = 1515618877975900 := rfl
  have prefix_238833087 : primes (238833087 : ℤ) = 1518874778394678 := by
    calc
      primes (238833087 : ℤ) = primes (238570943 : ℤ) + 3255900418778 := delta_238833087
      _ = (1515618877975900 : ℤ) + 3255900418778 := congrArg (· + (3255900418778 : ℤ)) prefix_238570943
      _ = 1518874778394678 := rfl
  have prefix_239095231 : primes (239095231 : ℤ) = 1522093626334058 := by
    calc
      primes (239095231 : ℤ) = primes (238833087 : ℤ) + 3218847939380 := delta_239095231
      _ = (1518874778394678 : ℤ) + 3218847939380 := congrArg (· + (3218847939380 : ℤ)) prefix_238833087
      _ = 1522093626334058 := rfl
  have prefix_239357375 : primes (239357375 : ℤ) = 1525328679545159 := by
    calc
      primes (239357375 : ℤ) = primes (239095231 : ℤ) + 3235053211101 := delta_239357375
      _ = (1522093626334058 : ℤ) + 3235053211101 := congrArg (· + (3235053211101 : ℤ)) prefix_239095231
      _ = 1525328679545159 := rfl
  have prefix_239619519 : primes (239619519 : ℤ) = 1528595059905460 := by
    calc
      primes (239619519 : ℤ) = primes (239357375 : ℤ) + 3266380360301 := delta_239619519
      _ = (1525328679545159 : ℤ) + 3266380360301 := congrArg (· + (3266380360301 : ℤ)) prefix_239357375
      _ = 1528595059905460 := rfl
  have prefix_239881663 : primes (239881663 : ℤ) = 1531860704963403 := by
    calc
      primes (239881663 : ℤ) = primes (239619519 : ℤ) + 3265645057943 := delta_239881663
      _ = (1528595059905460 : ℤ) + 3265645057943 := congrArg (· + (3265645057943 : ℤ)) prefix_239619519
      _ = 1531860704963403 := rfl
  have prefix_240143807 : primes (240143807 : ℤ) = 1535115282092701 := by
    calc
      primes (240143807 : ℤ) = primes (239881663 : ℤ) + 3254577129298 := delta_240143807
      _ = (1531860704963403 : ℤ) + 3254577129298 := congrArg (· + (3254577129298 : ℤ)) prefix_239881663
      _ = 1535115282092701 := rfl
  have prefix_240405951 : primes (240405951 : ℤ) = 1538400316229889 := by
    calc
      primes (240405951 : ℤ) = primes (240143807 : ℤ) + 3285034137188 := delta_240405951
      _ = (1535115282092701 : ℤ) + 3285034137188 := congrArg (· + (3285034137188 : ℤ)) prefix_240143807
      _ = 1538400316229889 := rfl
  have prefix_240668095 : primes (240668095 : ℤ) = 1541685806994684 := by
    calc
      primes (240668095 : ℤ) = primes (240405951 : ℤ) + 3285490764795 := delta_240668095
      _ = (1538400316229889 : ℤ) + 3285490764795 := congrArg (· + (3285490764795 : ℤ)) prefix_240405951
      _ = 1541685806994684 := rfl
  have prefix_240930239 : primes (240930239 : ℤ) = 1544965246003753 := by
    calc
      primes (240930239 : ℤ) = primes (240668095 : ℤ) + 3279439009069 := delta_240930239
      _ = (1541685806994684 : ℤ) + 3279439009069 := congrArg (· + (3279439009069 : ℤ)) prefix_240668095
      _ = 1544965246003753 := rfl
  have prefix_241192383 : primes (241192383 : ℤ) = 1548241517329658 := by
    calc
      primes (241192383 : ℤ) = primes (240930239 : ℤ) + 3276271325905 := delta_241192383
      _ = (1544965246003753 : ℤ) + 3276271325905 := congrArg (· + (3276271325905 : ℤ)) prefix_240930239
      _ = 1548241517329658 := rfl
  have prefix_241454527 : primes (241454527 : ℤ) = 1551502767504406 := by
    calc
      primes (241454527 : ℤ) = primes (241192383 : ℤ) + 3261250174748 := delta_241454527
      _ = (1548241517329658 : ℤ) + 3261250174748 := congrArg (· + (3261250174748 : ℤ)) prefix_241192383
      _ = 1551502767504406 := rfl
  have prefix_241716671 : primes (241716671 : ℤ) = 1554768757656575 := by
    calc
      primes (241716671 : ℤ) = primes (241454527 : ℤ) + 3265990152169 := delta_241716671
      _ = (1551502767504406 : ℤ) + 3265990152169 := congrArg (· + (3265990152169 : ℤ)) prefix_241454527
      _ = 1554768757656575 := rfl
  have prefix_241978815 : primes (241978815 : ℤ) = 1558054014917021 := by
    calc
      primes (241978815 : ℤ) = primes (241716671 : ℤ) + 3285257260446 := delta_241978815
      _ = (1554768757656575 : ℤ) + 3285257260446 := congrArg (· + (3285257260446 : ℤ)) prefix_241716671
      _ = 1558054014917021 := rfl
  have prefix_242240959 : primes (242240959 : ℤ) = 1561335329441180 := by
    calc
      primes (242240959 : ℤ) = primes (241978815 : ℤ) + 3281314524159 := delta_242240959
      _ = (1558054014917021 : ℤ) + 3281314524159 := congrArg (· + (3281314524159 : ℤ)) prefix_241978815
      _ = 1561335329441180 := rfl
  have prefix_242503103 : primes (242503103 : ℤ) = 1564615600412894 := by
    calc
      primes (242503103 : ℤ) = primes (242240959 : ℤ) + 3280270971714 := delta_242503103
      _ = (1561335329441180 : ℤ) + 3280270971714 := congrArg (· + (3280270971714 : ℤ)) prefix_242240959
      _ = 1564615600412894 := rfl
  have prefix_242765247 : primes (242765247 : ℤ) = 1567884131664141 := by
    calc
      primes (242765247 : ℤ) = primes (242503103 : ℤ) + 3268531251247 := delta_242765247
      _ = (1564615600412894 : ℤ) + 3268531251247 := congrArg (· + (3268531251247 : ℤ)) prefix_242503103
      _ = 1567884131664141 := rfl
  have prefix_243027391 : primes (243027391 : ℤ) = 1571178534651688 := by
    calc
      primes (243027391 : ℤ) = primes (242765247 : ℤ) + 3294402987547 := delta_243027391
      _ = (1567884131664141 : ℤ) + 3294402987547 := congrArg (· + (3294402987547 : ℤ)) prefix_242765247
      _ = 1571178534651688 := rfl
  have prefix_243289535 : primes (243289535 : ℤ) = 1574498627890118 := by
    calc
      primes (243289535 : ℤ) = primes (243027391 : ℤ) + 3320093238430 := delta_243289535
      _ = (1571178534651688 : ℤ) + 3320093238430 := congrArg (· + (3320093238430 : ℤ)) prefix_243027391
      _ = 1574498627890118 := rfl
  have prefix_243551679 : primes (243551679 : ℤ) = 1577785298792564 := by
    calc
      primes (243551679 : ℤ) = primes (243289535 : ℤ) + 3286670902446 := delta_243551679
      _ = (1574498627890118 : ℤ) + 3286670902446 := congrArg (· + (3286670902446 : ℤ)) prefix_243289535
      _ = 1577785298792564 := rfl
  have prefix_243813823 : primes (243813823 : ℤ) = 1581075986420920 := by
    calc
      primes (243813823 : ℤ) = primes (243551679 : ℤ) + 3290687628356 := delta_243813823
      _ = (1577785298792564 : ℤ) + 3290687628356 := congrArg (· + (3290687628356 : ℤ)) prefix_243551679
      _ = 1581075986420920 := rfl
  have prefix_244075967 : primes (244075967 : ℤ) = 1584375083939642 := by
    calc
      primes (244075967 : ℤ) = primes (243813823 : ℤ) + 3299097518722 := delta_244075967
      _ = (1581075986420920 : ℤ) + 3299097518722 := congrArg (· + (3299097518722 : ℤ)) prefix_243813823
      _ = 1584375083939642 := rfl
  have prefix_244338111 : primes (244338111 : ℤ) = 1587701427798431 := by
    calc
      primes (244338111 : ℤ) = primes (244075967 : ℤ) + 3326343858789 := delta_244338111
      _ = (1584375083939642 : ℤ) + 3326343858789 := congrArg (· + (3326343858789 : ℤ)) prefix_244075967
      _ = 1587701427798431 := rfl
  have prefix_244600255 : primes (244600255 : ℤ) = 1591028412219254 := by
    calc
      primes (244600255 : ℤ) = primes (244338111 : ℤ) + 3326984420823 := delta_244600255
      _ = (1587701427798431 : ℤ) + 3326984420823 := congrArg (· + (3326984420823 : ℤ)) prefix_244338111
      _ = 1591028412219254 := rfl
  have prefix_244862399 : primes (244862399 : ℤ) = 1594393960904304 := by
    calc
      primes (244862399 : ℤ) = primes (244600255 : ℤ) + 3365548685050 := delta_244862399
      _ = (1591028412219254 : ℤ) + 3365548685050 := congrArg (· + (3365548685050 : ℤ)) prefix_244600255
      _ = 1594393960904304 := rfl
  have prefix_245124543 : primes (245124543 : ℤ) = 1597726111272263 := by
    calc
      primes (245124543 : ℤ) = primes (244862399 : ℤ) + 3332150367959 := delta_245124543
      _ = (1594393960904304 : ℤ) + 3332150367959 := congrArg (· + (3332150367959 : ℤ)) prefix_244862399
      _ = 1597726111272263 := rfl
  have prefix_245386687 : primes (245386687 : ℤ) = 1601070907148315 := by
    calc
      primes (245386687 : ℤ) = primes (245124543 : ℤ) + 3344795876052 := delta_245386687
      _ = (1597726111272263 : ℤ) + 3344795876052 := congrArg (· + (3344795876052 : ℤ)) prefix_245124543
      _ = 1601070907148315 := rfl
  have prefix_245648639 : primes (245648639 : ℤ) = 1604393495162324 := by
    calc
      primes (245648639 : ℤ) = primes (245386687 : ℤ) + 3322588014009 := delta_245648639
      _ = (1601070907148315 : ℤ) + 3322588014009 := congrArg (· + (3322588014009 : ℤ)) prefix_245386687
      _ = 1604393495162324 := rfl
  exact prefix_245648639

#print axioms endpoint

end OMA.S_mo_212985.BitSieve.Certified.Aggregate240SecondPart006
