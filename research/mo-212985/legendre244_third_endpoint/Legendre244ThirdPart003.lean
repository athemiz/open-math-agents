import SomaDaMascaraPrima
import Legendre244ThirdRows

namespace OMA.S_mo_212985.BitSieve.Certified.Legendre244ThirdPart003

open Progress Legendre244Rows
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

private theorem delta_287591679 : primes (287591679 : ℤ) = primes (287329535 : ℤ) + 3868071366984 :=
  aggregate_segment (a := 287329535) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (287329535+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (287329535+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_287853823 : primes (287853823 : ℤ) = primes (287591679 : ℤ) + 3869593762411 :=
  aggregate_segment (a := 287591679) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (287591679+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (287591679+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_288115967 : primes (288115967 : ℤ) = primes (287853823 : ℤ) + 3878011426934 :=
  aggregate_segment (a := 287853823) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (287853823+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (287853823+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_288378111 : primes (288378111 : ℤ) = primes (288115967 : ℤ) + 3851853943913 :=
  aggregate_segment (a := 288115967) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (288115967+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (288115967+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_288640255 : primes (288640255 : ℤ) = primes (288378111 : ℤ) + 3913916134022 :=
  aggregate_segment (a := 288378111) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (288378111+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (288378111+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_288902399 : primes (288902399 : ℤ) = primes (288640255 : ℤ) + 3885994548887 :=
  aggregate_segment (a := 288640255) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (288640255+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (288640255+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_289164543 : primes (289164543 : ℤ) = primes (288902399 : ℤ) + 3876508338324 :=
  aggregate_segment (a := 288902399) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (288902399+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (288902399+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_289426687 : primes (289426687 : ℤ) = primes (289164543 : ℤ) + 3894500230326 :=
  aggregate_segment (a := 289164543) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (289164543+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (289164543+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_289688831 : primes (289688831 : ℤ) = primes (289426687 : ℤ) + 3908740187841 :=
  aggregate_segment (a := 289426687) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (289426687+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (289426687+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_289950975 : primes (289950975 : ℤ) = primes (289688831 : ℤ) + 3930817856255 :=
  aggregate_segment (a := 289688831) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (289688831+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (289688831+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_290213119 : primes (290213119 : ℤ) = primes (289950975 : ℤ) + 3861863534241 :=
  aggregate_segment (a := 289950975) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (289950975+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (289950975+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_290475263 : primes (290475263 : ℤ) = primes (290213119 : ℤ) + 3901358480767 :=
  aggregate_segment (a := 290213119) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (290213119+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (290213119+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_290737407 : primes (290737407 : ℤ) = primes (290475263 : ℤ) + 3879021228072 :=
  aggregate_segment (a := 290475263) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (290475263+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (290475263+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_290999551 : primes (290999551 : ℤ) = primes (290737407 : ℤ) + 3942435607246 :=
  aggregate_segment (a := 290737407) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (290737407+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (290737407+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_291261695 : primes (291261695 : ℤ) = primes (290999551 : ℤ) + 3934344043774 :=
  aggregate_segment (a := 290999551) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (290999551+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (290999551+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_291523839 : primes (291523839 : ℤ) = primes (291261695 : ℤ) + 3894462022483 :=
  aggregate_segment (a := 291261695) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (291261695+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (291261695+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_291785983 : primes (291785983 : ℤ) = primes (291523839 : ℤ) + 3922473128493 :=
  aggregate_segment (a := 291523839) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (291523839+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (291523839+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_292048127 : primes (292048127 : ℤ) = primes (291785983 : ℤ) + 3961901664118 :=
  aggregate_segment (a := 291785983) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (291785983+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (291785983+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_292310271 : primes (292310271 : ℤ) = primes (292048127 : ℤ) + 3930683479149 :=
  aggregate_segment (a := 292048127) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (292048127+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (292048127+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_292572415 : primes (292572415 : ℤ) = primes (292310271 : ℤ) + 3939767169244 :=
  aggregate_segment (a := 292310271) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (292310271+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (292310271+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_292834559 : primes (292834559 : ℤ) = primes (292572415 : ℤ) + 3921934179965 :=
  aggregate_segment (a := 292572415) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (292572415+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (292572415+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_293096703 : primes (293096703 : ℤ) = primes (292834559 : ℤ) + 3950941479036 :=
  aggregate_segment (a := 292834559) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (292834559+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (292834559+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_293358847 : primes (293358847 : ℤ) = primes (293096703 : ℤ) + 3915173163492 :=
  aggregate_segment (a := 293096703) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (293096703+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (293096703+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_293620991 : primes (293620991 : ℤ) = primes (293358847 : ℤ) + 3947438360312 :=
  aggregate_segment (a := 293358847) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (293358847+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (293358847+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_293883135 : primes (293883135 : ℤ) = primes (293620991 : ℤ) + 3975347544361 :=
  aggregate_segment (a := 293620991) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (293620991+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (293620991+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_294145279 : primes (294145279 : ℤ) = primes (293883135 : ℤ) + 3956541796559 :=
  aggregate_segment (a := 293883135) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (293883135+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (293883135+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_294407423 : primes (294407423 : ℤ) = primes (294145279 : ℤ) + 3977148200321 :=
  aggregate_segment (a := 294145279) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (294145279+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (294145279+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_294669567 : primes (294669567 : ℤ) = primes (294407423 : ℤ) + 3959775062784 :=
  aggregate_segment (a := 294407423) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (294407423+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (294407423+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_294931711 : primes (294931711 : ℤ) = primes (294669567 : ℤ) + 3969788184732 :=
  aggregate_segment (a := 294669567) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (294669567+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (294669567+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_295193855 : primes (295193855 : ℤ) = primes (294931711 : ℤ) + 3919320213245 :=
  aggregate_segment (a := 294931711) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (294931711+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (294931711+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_295455999 : primes (295455999 : ℤ) = primes (295193855 : ℤ) + 3957650243901 :=
  aggregate_segment (a := 295193855) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (295193855+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (295193855+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_295718143 : primes (295718143 : ℤ) = primes (295455999 : ℤ) + 3970913421912 :=
  aggregate_segment (a := 295455999) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (295455999+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (295455999+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_295980287 : primes (295980287 : ℤ) = primes (295718143 : ℤ) + 3969995752271 :=
  aggregate_segment (a := 295718143) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (295718143+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (295718143+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_296242431 : primes (296242431 : ℤ) = primes (295980287 : ℤ) + 3993054682019 :=
  aggregate_segment (a := 295980287) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (295980287+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (295980287+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_296504575 : primes (296504575 : ℤ) = primes (296242431 : ℤ) + 3998668996708 :=
  aggregate_segment (a := 296242431) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (296242431+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (296242431+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_296766719 : primes (296766719 : ℤ) = primes (296504575 : ℤ) + 3981144914205 :=
  aggregate_segment (a := 296504575) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (296504575+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (296504575+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_297028863 : primes (297028863 : ℤ) = primes (296766719 : ℤ) + 3978432001364 :=
  aggregate_segment (a := 296766719) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (296766719+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (296766719+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_297291007 : primes (297291007 : ℤ) = primes (297028863 : ℤ) + 4018501789377 :=
  aggregate_segment (a := 297028863) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (297028863+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (297028863+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_297553151 : primes (297553151 : ℤ) = primes (297291007 : ℤ) + 3969988988604 :=
  aggregate_segment (a := 297291007) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (297291007+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (297291007+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_297815295 : primes (297815295 : ℤ) = primes (297553151 : ℤ) + 4002366861089 :=
  aggregate_segment (a := 297553151) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (297553151+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (297553151+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_298077439 : primes (298077439 : ℤ) = primes (297815295 : ℤ) + 4020783562211 :=
  aggregate_segment (a := 297815295) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (297815295+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (297815295+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_298339583 : primes (298339583 : ℤ) = primes (298077439 : ℤ) + 4002862506481 :=
  aggregate_segment (a := 298077439) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (298077439+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (298077439+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_298601727 : primes (298601727 : ℤ) = primes (298339583 : ℤ) + 4004572515807 :=
  aggregate_segment (a := 298339583) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (298339583+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (298339583+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_298863871 : primes (298863871 : ℤ) = primes (298601727 : ℤ) + 3985097018918 :=
  aggregate_segment (a := 298601727) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (298601727+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (298601727+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_299126015 : primes (299126015 : ℤ) = primes (298863871 : ℤ) + 4006538855684 :=
  aggregate_segment (a := 298863871) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (298863871+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (298863871+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_299388159 : primes (299388159 : ℤ) = primes (299126015 : ℤ) + 4015432030404 :=
  aggregate_segment (a := 299126015) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (299126015+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (299126015+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_299650303 : primes (299650303 : ℤ) = primes (299388159 : ℤ) + 4029724139402 :=
  aggregate_segment (a := 299388159) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (299388159+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (299388159+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_299912447 : primes (299912447 : ℤ) = primes (299650303 : ℤ) + 4040448719072 :=
  aggregate_segment (a := 299650303) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (299650303+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (299650303+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_300174591 : primes (300174591 : ℤ) = primes (299912447 : ℤ) + 4032876437133 :=
  aggregate_segment (a := 299912447) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (299912447+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (299912447+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_300436735 : primes (300436735 : ℤ) = primes (300174591 : ℤ) + 4047518374672 :=
  aggregate_segment (a := 300174591) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (300174591+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (300174591+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_300698879 : primes (300698879 : ℤ) = primes (300436735 : ℤ) + 4034221589010 :=
  aggregate_segment (a := 300436735) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (300436735+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (300436735+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_300961023 : primes (300961023 : ℤ) = primes (300698879 : ℤ) + 4059402274590 :=
  aggregate_segment (a := 300698879) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (300698879+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (300698879+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_301223167 : primes (301223167 : ℤ) = primes (300961023 : ℤ) + 4030722577897 :=
  aggregate_segment (a := 300961023) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (300961023+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (300961023+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_301485311 : primes (301485311 : ℤ) = primes (301223167 : ℤ) + 4073707829152 :=
  aggregate_segment (a := 301223167) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (301223167+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (301223167+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_301747455 : primes (301747455 : ℤ) = primes (301485311 : ℤ) + 4041664198812 :=
  aggregate_segment (a := 301485311) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (301485311+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (301485311+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_302009599 : primes (302009599 : ℤ) = primes (301747455 : ℤ) + 4049708670031 :=
  aggregate_segment (a := 301747455) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (301747455+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (301747455+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_302271743 : primes (302271743 : ℤ) = primes (302009599 : ℤ) + 4042940719167 :=
  aggregate_segment (a := 302009599) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (302009599+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (302009599+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_302533887 : primes (302533887 : ℤ) = primes (302271743 : ℤ) + 4062479687012 :=
  aggregate_segment (a := 302271743) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (302271743+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (302271743+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_302796031 : primes (302796031 : ℤ) = primes (302533887 : ℤ) + 4056613658741 :=
  aggregate_segment (a := 302533887) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (302533887+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (302533887+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_303058175 : primes (303058175 : ℤ) = primes (302796031 : ℤ) + 4051654148239 :=
  aggregate_segment (a := 302796031) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (302796031+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (302796031+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_303320319 : primes (303320319 : ℤ) = primes (303058175 : ℤ) + 4065155885224 :=
  aggregate_segment (a := 303058175) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (303058175+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (303058175+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_303582463 : primes (303582463 : ℤ) = primes (303320319 : ℤ) + 4075955048724 :=
  aggregate_segment (a := 303320319) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (303320319+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (303320319+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_303844607 : primes (303844607 : ℤ) = primes (303582463 : ℤ) + 4028451087954 :=
  aggregate_segment (a := 303582463) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (303582463+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (303582463+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_304106751 : primes (304106751 : ℤ) = primes (303844607 : ℤ) + 4072355880121 :=
  aggregate_segment (a := 303844607) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (303844607+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (303844607+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_304368895 : primes (304368895 : ℤ) = primes (304106751 : ℤ) + 4104475167063 :=
  aggregate_segment (a := 304106751) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (304106751+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (304106751+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_304631039 : primes (304631039 : ℤ) = primes (304368895 : ℤ) + 4111966747162 :=
  aggregate_segment (a := 304368895) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (304368895+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (304368895+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_304893183 : primes (304893183 : ℤ) = primes (304631039 : ℤ) + 4100573863329 :=
  aggregate_segment (a := 304631039) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (304631039+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (304631039+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_305155327 : primes (305155327 : ℤ) = primes (304893183 : ℤ) + 4110199342251 :=
  aggregate_segment (a := 304893183) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (304893183+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (304893183+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_305417471 : primes (305417471 : ℤ) = primes (305155327 : ℤ) + 4059706014996 :=
  aggregate_segment (a := 305155327) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (305155327+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (305155327+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_305679615 : primes (305679615 : ℤ) = primes (305417471 : ℤ) + 4120626096460 :=
  aggregate_segment (a := 305417471) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (305417471+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (305417471+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_305941759 : primes (305941759 : ℤ) = primes (305679615 : ℤ) + 4104282118911 :=
  aggregate_segment (a := 305679615) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (305679615+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (305679615+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_306203903 : primes (306203903 : ℤ) = primes (305941759 : ℤ) + 4121569721318 :=
  aggregate_segment (a := 305941759) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (305941759+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (305941759+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_306466047 : primes (306466047 : ℤ) = primes (306203903 : ℤ) + 4115607931327 :=
  aggregate_segment (a := 306203903) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (306203903+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (306203903+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_306728191 : primes (306728191 : ℤ) = primes (306466047 : ℤ) + 4101045046288 :=
  aggregate_segment (a := 306466047) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (306466047+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (306466047+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_306990335 : primes (306990335 : ℤ) = primes (306728191 : ℤ) + 4115598138400 :=
  aggregate_segment (a := 306728191) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (306728191+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (306728191+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_307252479 : primes (307252479 : ℤ) = primes (306990335 : ℤ) + 4136927308544 :=
  aggregate_segment (a := 306990335) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (306990335+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (306990335+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_307514623 : primes (307514623 : ℤ) = primes (307252479 : ℤ) + 4141073867288 :=
  aggregate_segment (a := 307252479) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (307252479+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (307252479+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_307776767 : primes (307776767 : ℤ) = primes (307514623 : ℤ) + 4099693294952 :=
  aggregate_segment (a := 307514623) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (307514623+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (307514623+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_308038911 : primes (308038911 : ℤ) = primes (307776767 : ℤ) + 4150921839711 :=
  aggregate_segment (a := 307776767) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (307776767+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (307776767+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_308301055 : primes (308301055 : ℤ) = primes (308038911 : ℤ) + 4177868651551 :=
  aggregate_segment (a := 308038911) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (308038911+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (308038911+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

theorem endpoint (anchor : primes (287329535 : ℤ) = 2176808668340816) : primes (308301055 : ℤ) = 2496992134894566 := by
  have prefix_287591679 : primes (287591679 : ℤ) = 2180676739707800 := by
    calc
      primes (287591679 : ℤ) = primes (287329535 : ℤ) + 3868071366984 := delta_287591679
      _ = (2176808668340816 : ℤ) + 3868071366984 := congrArg (· + (3868071366984 : ℤ)) anchor
      _ = 2180676739707800 := rfl
  have prefix_287853823 : primes (287853823 : ℤ) = 2184546333470211 := by
    calc
      primes (287853823 : ℤ) = primes (287591679 : ℤ) + 3869593762411 := delta_287853823
      _ = (2180676739707800 : ℤ) + 3869593762411 := congrArg (· + (3869593762411 : ℤ)) prefix_287591679
      _ = 2184546333470211 := rfl
  have prefix_288115967 : primes (288115967 : ℤ) = 2188424344897145 := by
    calc
      primes (288115967 : ℤ) = primes (287853823 : ℤ) + 3878011426934 := delta_288115967
      _ = (2184546333470211 : ℤ) + 3878011426934 := congrArg (· + (3878011426934 : ℤ)) prefix_287853823
      _ = 2188424344897145 := rfl
  have prefix_288378111 : primes (288378111 : ℤ) = 2192276198841058 := by
    calc
      primes (288378111 : ℤ) = primes (288115967 : ℤ) + 3851853943913 := delta_288378111
      _ = (2188424344897145 : ℤ) + 3851853943913 := congrArg (· + (3851853943913 : ℤ)) prefix_288115967
      _ = 2192276198841058 := rfl
  have prefix_288640255 : primes (288640255 : ℤ) = 2196190114975080 := by
    calc
      primes (288640255 : ℤ) = primes (288378111 : ℤ) + 3913916134022 := delta_288640255
      _ = (2192276198841058 : ℤ) + 3913916134022 := congrArg (· + (3913916134022 : ℤ)) prefix_288378111
      _ = 2196190114975080 := rfl
  have prefix_288902399 : primes (288902399 : ℤ) = 2200076109523967 := by
    calc
      primes (288902399 : ℤ) = primes (288640255 : ℤ) + 3885994548887 := delta_288902399
      _ = (2196190114975080 : ℤ) + 3885994548887 := congrArg (· + (3885994548887 : ℤ)) prefix_288640255
      _ = 2200076109523967 := rfl
  have prefix_289164543 : primes (289164543 : ℤ) = 2203952617862291 := by
    calc
      primes (289164543 : ℤ) = primes (288902399 : ℤ) + 3876508338324 := delta_289164543
      _ = (2200076109523967 : ℤ) + 3876508338324 := congrArg (· + (3876508338324 : ℤ)) prefix_288902399
      _ = 2203952617862291 := rfl
  have prefix_289426687 : primes (289426687 : ℤ) = 2207847118092617 := by
    calc
      primes (289426687 : ℤ) = primes (289164543 : ℤ) + 3894500230326 := delta_289426687
      _ = (2203952617862291 : ℤ) + 3894500230326 := congrArg (· + (3894500230326 : ℤ)) prefix_289164543
      _ = 2207847118092617 := rfl
  have prefix_289688831 : primes (289688831 : ℤ) = 2211755858280458 := by
    calc
      primes (289688831 : ℤ) = primes (289426687 : ℤ) + 3908740187841 := delta_289688831
      _ = (2207847118092617 : ℤ) + 3908740187841 := congrArg (· + (3908740187841 : ℤ)) prefix_289426687
      _ = 2211755858280458 := rfl
  have prefix_289950975 : primes (289950975 : ℤ) = 2215686676136713 := by
    calc
      primes (289950975 : ℤ) = primes (289688831 : ℤ) + 3930817856255 := delta_289950975
      _ = (2211755858280458 : ℤ) + 3930817856255 := congrArg (· + (3930817856255 : ℤ)) prefix_289688831
      _ = 2215686676136713 := rfl
  have prefix_290213119 : primes (290213119 : ℤ) = 2219548539670954 := by
    calc
      primes (290213119 : ℤ) = primes (289950975 : ℤ) + 3861863534241 := delta_290213119
      _ = (2215686676136713 : ℤ) + 3861863534241 := congrArg (· + (3861863534241 : ℤ)) prefix_289950975
      _ = 2219548539670954 := rfl
  have prefix_290475263 : primes (290475263 : ℤ) = 2223449898151721 := by
    calc
      primes (290475263 : ℤ) = primes (290213119 : ℤ) + 3901358480767 := delta_290475263
      _ = (2219548539670954 : ℤ) + 3901358480767 := congrArg (· + (3901358480767 : ℤ)) prefix_290213119
      _ = 2223449898151721 := rfl
  have prefix_290737407 : primes (290737407 : ℤ) = 2227328919379793 := by
    calc
      primes (290737407 : ℤ) = primes (290475263 : ℤ) + 3879021228072 := delta_290737407
      _ = (2223449898151721 : ℤ) + 3879021228072 := congrArg (· + (3879021228072 : ℤ)) prefix_290475263
      _ = 2227328919379793 := rfl
  have prefix_290999551 : primes (290999551 : ℤ) = 2231271354987039 := by
    calc
      primes (290999551 : ℤ) = primes (290737407 : ℤ) + 3942435607246 := delta_290999551
      _ = (2227328919379793 : ℤ) + 3942435607246 := congrArg (· + (3942435607246 : ℤ)) prefix_290737407
      _ = 2231271354987039 := rfl
  have prefix_291261695 : primes (291261695 : ℤ) = 2235205699030813 := by
    calc
      primes (291261695 : ℤ) = primes (290999551 : ℤ) + 3934344043774 := delta_291261695
      _ = (2231271354987039 : ℤ) + 3934344043774 := congrArg (· + (3934344043774 : ℤ)) prefix_290999551
      _ = 2235205699030813 := rfl
  have prefix_291523839 : primes (291523839 : ℤ) = 2239100161053296 := by
    calc
      primes (291523839 : ℤ) = primes (291261695 : ℤ) + 3894462022483 := delta_291523839
      _ = (2235205699030813 : ℤ) + 3894462022483 := congrArg (· + (3894462022483 : ℤ)) prefix_291261695
      _ = 2239100161053296 := rfl
  have prefix_291785983 : primes (291785983 : ℤ) = 2243022634181789 := by
    calc
      primes (291785983 : ℤ) = primes (291523839 : ℤ) + 3922473128493 := delta_291785983
      _ = (2239100161053296 : ℤ) + 3922473128493 := congrArg (· + (3922473128493 : ℤ)) prefix_291523839
      _ = 2243022634181789 := rfl
  have prefix_292048127 : primes (292048127 : ℤ) = 2246984535845907 := by
    calc
      primes (292048127 : ℤ) = primes (291785983 : ℤ) + 3961901664118 := delta_292048127
      _ = (2243022634181789 : ℤ) + 3961901664118 := congrArg (· + (3961901664118 : ℤ)) prefix_291785983
      _ = 2246984535845907 := rfl
  have prefix_292310271 : primes (292310271 : ℤ) = 2250915219325056 := by
    calc
      primes (292310271 : ℤ) = primes (292048127 : ℤ) + 3930683479149 := delta_292310271
      _ = (2246984535845907 : ℤ) + 3930683479149 := congrArg (· + (3930683479149 : ℤ)) prefix_292048127
      _ = 2250915219325056 := rfl
  have prefix_292572415 : primes (292572415 : ℤ) = 2254854986494300 := by
    calc
      primes (292572415 : ℤ) = primes (292310271 : ℤ) + 3939767169244 := delta_292572415
      _ = (2250915219325056 : ℤ) + 3939767169244 := congrArg (· + (3939767169244 : ℤ)) prefix_292310271
      _ = 2254854986494300 := rfl
  have prefix_292834559 : primes (292834559 : ℤ) = 2258776920674265 := by
    calc
      primes (292834559 : ℤ) = primes (292572415 : ℤ) + 3921934179965 := delta_292834559
      _ = (2254854986494300 : ℤ) + 3921934179965 := congrArg (· + (3921934179965 : ℤ)) prefix_292572415
      _ = 2258776920674265 := rfl
  have prefix_293096703 : primes (293096703 : ℤ) = 2262727862153301 := by
    calc
      primes (293096703 : ℤ) = primes (292834559 : ℤ) + 3950941479036 := delta_293096703
      _ = (2258776920674265 : ℤ) + 3950941479036 := congrArg (· + (3950941479036 : ℤ)) prefix_292834559
      _ = 2262727862153301 := rfl
  have prefix_293358847 : primes (293358847 : ℤ) = 2266643035316793 := by
    calc
      primes (293358847 : ℤ) = primes (293096703 : ℤ) + 3915173163492 := delta_293358847
      _ = (2262727862153301 : ℤ) + 3915173163492 := congrArg (· + (3915173163492 : ℤ)) prefix_293096703
      _ = 2266643035316793 := rfl
  have prefix_293620991 : primes (293620991 : ℤ) = 2270590473677105 := by
    calc
      primes (293620991 : ℤ) = primes (293358847 : ℤ) + 3947438360312 := delta_293620991
      _ = (2266643035316793 : ℤ) + 3947438360312 := congrArg (· + (3947438360312 : ℤ)) prefix_293358847
      _ = 2270590473677105 := rfl
  have prefix_293883135 : primes (293883135 : ℤ) = 2274565821221466 := by
    calc
      primes (293883135 : ℤ) = primes (293620991 : ℤ) + 3975347544361 := delta_293883135
      _ = (2270590473677105 : ℤ) + 3975347544361 := congrArg (· + (3975347544361 : ℤ)) prefix_293620991
      _ = 2274565821221466 := rfl
  have prefix_294145279 : primes (294145279 : ℤ) = 2278522363018025 := by
    calc
      primes (294145279 : ℤ) = primes (293883135 : ℤ) + 3956541796559 := delta_294145279
      _ = (2274565821221466 : ℤ) + 3956541796559 := congrArg (· + (3956541796559 : ℤ)) prefix_293883135
      _ = 2278522363018025 := rfl
  have prefix_294407423 : primes (294407423 : ℤ) = 2282499511218346 := by
    calc
      primes (294407423 : ℤ) = primes (294145279 : ℤ) + 3977148200321 := delta_294407423
      _ = (2278522363018025 : ℤ) + 3977148200321 := congrArg (· + (3977148200321 : ℤ)) prefix_294145279
      _ = 2282499511218346 := rfl
  have prefix_294669567 : primes (294669567 : ℤ) = 2286459286281130 := by
    calc
      primes (294669567 : ℤ) = primes (294407423 : ℤ) + 3959775062784 := delta_294669567
      _ = (2282499511218346 : ℤ) + 3959775062784 := congrArg (· + (3959775062784 : ℤ)) prefix_294407423
      _ = 2286459286281130 := rfl
  have prefix_294931711 : primes (294931711 : ℤ) = 2290429074465862 := by
    calc
      primes (294931711 : ℤ) = primes (294669567 : ℤ) + 3969788184732 := delta_294931711
      _ = (2286459286281130 : ℤ) + 3969788184732 := congrArg (· + (3969788184732 : ℤ)) prefix_294669567
      _ = 2290429074465862 := rfl
  have prefix_295193855 : primes (295193855 : ℤ) = 2294348394679107 := by
    calc
      primes (295193855 : ℤ) = primes (294931711 : ℤ) + 3919320213245 := delta_295193855
      _ = (2290429074465862 : ℤ) + 3919320213245 := congrArg (· + (3919320213245 : ℤ)) prefix_294931711
      _ = 2294348394679107 := rfl
  have prefix_295455999 : primes (295455999 : ℤ) = 2298306044923008 := by
    calc
      primes (295455999 : ℤ) = primes (295193855 : ℤ) + 3957650243901 := delta_295455999
      _ = (2294348394679107 : ℤ) + 3957650243901 := congrArg (· + (3957650243901 : ℤ)) prefix_295193855
      _ = 2298306044923008 := rfl
  have prefix_295718143 : primes (295718143 : ℤ) = 2302276958344920 := by
    calc
      primes (295718143 : ℤ) = primes (295455999 : ℤ) + 3970913421912 := delta_295718143
      _ = (2298306044923008 : ℤ) + 3970913421912 := congrArg (· + (3970913421912 : ℤ)) prefix_295455999
      _ = 2302276958344920 := rfl
  have prefix_295980287 : primes (295980287 : ℤ) = 2306246954097191 := by
    calc
      primes (295980287 : ℤ) = primes (295718143 : ℤ) + 3969995752271 := delta_295980287
      _ = (2302276958344920 : ℤ) + 3969995752271 := congrArg (· + (3969995752271 : ℤ)) prefix_295718143
      _ = 2306246954097191 := rfl
  have prefix_296242431 : primes (296242431 : ℤ) = 2310240008779210 := by
    calc
      primes (296242431 : ℤ) = primes (295980287 : ℤ) + 3993054682019 := delta_296242431
      _ = (2306246954097191 : ℤ) + 3993054682019 := congrArg (· + (3993054682019 : ℤ)) prefix_295980287
      _ = 2310240008779210 := rfl
  have prefix_296504575 : primes (296504575 : ℤ) = 2314238677775918 := by
    calc
      primes (296504575 : ℤ) = primes (296242431 : ℤ) + 3998668996708 := delta_296504575
      _ = (2310240008779210 : ℤ) + 3998668996708 := congrArg (· + (3998668996708 : ℤ)) prefix_296242431
      _ = 2314238677775918 := rfl
  have prefix_296766719 : primes (296766719 : ℤ) = 2318219822690123 := by
    calc
      primes (296766719 : ℤ) = primes (296504575 : ℤ) + 3981144914205 := delta_296766719
      _ = (2314238677775918 : ℤ) + 3981144914205 := congrArg (· + (3981144914205 : ℤ)) prefix_296504575
      _ = 2318219822690123 := rfl
  have prefix_297028863 : primes (297028863 : ℤ) = 2322198254691487 := by
    calc
      primes (297028863 : ℤ) = primes (296766719 : ℤ) + 3978432001364 := delta_297028863
      _ = (2318219822690123 : ℤ) + 3978432001364 := congrArg (· + (3978432001364 : ℤ)) prefix_296766719
      _ = 2322198254691487 := rfl
  have prefix_297291007 : primes (297291007 : ℤ) = 2326216756480864 := by
    calc
      primes (297291007 : ℤ) = primes (297028863 : ℤ) + 4018501789377 := delta_297291007
      _ = (2322198254691487 : ℤ) + 4018501789377 := congrArg (· + (4018501789377 : ℤ)) prefix_297028863
      _ = 2326216756480864 := rfl
  have prefix_297553151 : primes (297553151 : ℤ) = 2330186745469468 := by
    calc
      primes (297553151 : ℤ) = primes (297291007 : ℤ) + 3969988988604 := delta_297553151
      _ = (2326216756480864 : ℤ) + 3969988988604 := congrArg (· + (3969988988604 : ℤ)) prefix_297291007
      _ = 2330186745469468 := rfl
  have prefix_297815295 : primes (297815295 : ℤ) = 2334189112330557 := by
    calc
      primes (297815295 : ℤ) = primes (297553151 : ℤ) + 4002366861089 := delta_297815295
      _ = (2330186745469468 : ℤ) + 4002366861089 := congrArg (· + (4002366861089 : ℤ)) prefix_297553151
      _ = 2334189112330557 := rfl
  have prefix_298077439 : primes (298077439 : ℤ) = 2338209895892768 := by
    calc
      primes (298077439 : ℤ) = primes (297815295 : ℤ) + 4020783562211 := delta_298077439
      _ = (2334189112330557 : ℤ) + 4020783562211 := congrArg (· + (4020783562211 : ℤ)) prefix_297815295
      _ = 2338209895892768 := rfl
  have prefix_298339583 : primes (298339583 : ℤ) = 2342212758399249 := by
    calc
      primes (298339583 : ℤ) = primes (298077439 : ℤ) + 4002862506481 := delta_298339583
      _ = (2338209895892768 : ℤ) + 4002862506481 := congrArg (· + (4002862506481 : ℤ)) prefix_298077439
      _ = 2342212758399249 := rfl
  have prefix_298601727 : primes (298601727 : ℤ) = 2346217330915056 := by
    calc
      primes (298601727 : ℤ) = primes (298339583 : ℤ) + 4004572515807 := delta_298601727
      _ = (2342212758399249 : ℤ) + 4004572515807 := congrArg (· + (4004572515807 : ℤ)) prefix_298339583
      _ = 2346217330915056 := rfl
  have prefix_298863871 : primes (298863871 : ℤ) = 2350202427933974 := by
    calc
      primes (298863871 : ℤ) = primes (298601727 : ℤ) + 3985097018918 := delta_298863871
      _ = (2346217330915056 : ℤ) + 3985097018918 := congrArg (· + (3985097018918 : ℤ)) prefix_298601727
      _ = 2350202427933974 := rfl
  have prefix_299126015 : primes (299126015 : ℤ) = 2354208966789658 := by
    calc
      primes (299126015 : ℤ) = primes (298863871 : ℤ) + 4006538855684 := delta_299126015
      _ = (2350202427933974 : ℤ) + 4006538855684 := congrArg (· + (4006538855684 : ℤ)) prefix_298863871
      _ = 2354208966789658 := rfl
  have prefix_299388159 : primes (299388159 : ℤ) = 2358224398820062 := by
    calc
      primes (299388159 : ℤ) = primes (299126015 : ℤ) + 4015432030404 := delta_299388159
      _ = (2354208966789658 : ℤ) + 4015432030404 := congrArg (· + (4015432030404 : ℤ)) prefix_299126015
      _ = 2358224398820062 := rfl
  have prefix_299650303 : primes (299650303 : ℤ) = 2362254122959464 := by
    calc
      primes (299650303 : ℤ) = primes (299388159 : ℤ) + 4029724139402 := delta_299650303
      _ = (2358224398820062 : ℤ) + 4029724139402 := congrArg (· + (4029724139402 : ℤ)) prefix_299388159
      _ = 2362254122959464 := rfl
  have prefix_299912447 : primes (299912447 : ℤ) = 2366294571678536 := by
    calc
      primes (299912447 : ℤ) = primes (299650303 : ℤ) + 4040448719072 := delta_299912447
      _ = (2362254122959464 : ℤ) + 4040448719072 := congrArg (· + (4040448719072 : ℤ)) prefix_299650303
      _ = 2366294571678536 := rfl
  have prefix_300174591 : primes (300174591 : ℤ) = 2370327448115669 := by
    calc
      primes (300174591 : ℤ) = primes (299912447 : ℤ) + 4032876437133 := delta_300174591
      _ = (2366294571678536 : ℤ) + 4032876437133 := congrArg (· + (4032876437133 : ℤ)) prefix_299912447
      _ = 2370327448115669 := rfl
  have prefix_300436735 : primes (300436735 : ℤ) = 2374374966490341 := by
    calc
      primes (300436735 : ℤ) = primes (300174591 : ℤ) + 4047518374672 := delta_300436735
      _ = (2370327448115669 : ℤ) + 4047518374672 := congrArg (· + (4047518374672 : ℤ)) prefix_300174591
      _ = 2374374966490341 := rfl
  have prefix_300698879 : primes (300698879 : ℤ) = 2378409188079351 := by
    calc
      primes (300698879 : ℤ) = primes (300436735 : ℤ) + 4034221589010 := delta_300698879
      _ = (2374374966490341 : ℤ) + 4034221589010 := congrArg (· + (4034221589010 : ℤ)) prefix_300436735
      _ = 2378409188079351 := rfl
  have prefix_300961023 : primes (300961023 : ℤ) = 2382468590353941 := by
    calc
      primes (300961023 : ℤ) = primes (300698879 : ℤ) + 4059402274590 := delta_300961023
      _ = (2378409188079351 : ℤ) + 4059402274590 := congrArg (· + (4059402274590 : ℤ)) prefix_300698879
      _ = 2382468590353941 := rfl
  have prefix_301223167 : primes (301223167 : ℤ) = 2386499312931838 := by
    calc
      primes (301223167 : ℤ) = primes (300961023 : ℤ) + 4030722577897 := delta_301223167
      _ = (2382468590353941 : ℤ) + 4030722577897 := congrArg (· + (4030722577897 : ℤ)) prefix_300961023
      _ = 2386499312931838 := rfl
  have prefix_301485311 : primes (301485311 : ℤ) = 2390573020760990 := by
    calc
      primes (301485311 : ℤ) = primes (301223167 : ℤ) + 4073707829152 := delta_301485311
      _ = (2386499312931838 : ℤ) + 4073707829152 := congrArg (· + (4073707829152 : ℤ)) prefix_301223167
      _ = 2390573020760990 := rfl
  have prefix_301747455 : primes (301747455 : ℤ) = 2394614684959802 := by
    calc
      primes (301747455 : ℤ) = primes (301485311 : ℤ) + 4041664198812 := delta_301747455
      _ = (2390573020760990 : ℤ) + 4041664198812 := congrArg (· + (4041664198812 : ℤ)) prefix_301485311
      _ = 2394614684959802 := rfl
  have prefix_302009599 : primes (302009599 : ℤ) = 2398664393629833 := by
    calc
      primes (302009599 : ℤ) = primes (301747455 : ℤ) + 4049708670031 := delta_302009599
      _ = (2394614684959802 : ℤ) + 4049708670031 := congrArg (· + (4049708670031 : ℤ)) prefix_301747455
      _ = 2398664393629833 := rfl
  have prefix_302271743 : primes (302271743 : ℤ) = 2402707334349000 := by
    calc
      primes (302271743 : ℤ) = primes (302009599 : ℤ) + 4042940719167 := delta_302271743
      _ = (2398664393629833 : ℤ) + 4042940719167 := congrArg (· + (4042940719167 : ℤ)) prefix_302009599
      _ = 2402707334349000 := rfl
  have prefix_302533887 : primes (302533887 : ℤ) = 2406769814036012 := by
    calc
      primes (302533887 : ℤ) = primes (302271743 : ℤ) + 4062479687012 := delta_302533887
      _ = (2402707334349000 : ℤ) + 4062479687012 := congrArg (· + (4062479687012 : ℤ)) prefix_302271743
      _ = 2406769814036012 := rfl
  have prefix_302796031 : primes (302796031 : ℤ) = 2410826427694753 := by
    calc
      primes (302796031 : ℤ) = primes (302533887 : ℤ) + 4056613658741 := delta_302796031
      _ = (2406769814036012 : ℤ) + 4056613658741 := congrArg (· + (4056613658741 : ℤ)) prefix_302533887
      _ = 2410826427694753 := rfl
  have prefix_303058175 : primes (303058175 : ℤ) = 2414878081842992 := by
    calc
      primes (303058175 : ℤ) = primes (302796031 : ℤ) + 4051654148239 := delta_303058175
      _ = (2410826427694753 : ℤ) + 4051654148239 := congrArg (· + (4051654148239 : ℤ)) prefix_302796031
      _ = 2414878081842992 := rfl
  have prefix_303320319 : primes (303320319 : ℤ) = 2418943237728216 := by
    calc
      primes (303320319 : ℤ) = primes (303058175 : ℤ) + 4065155885224 := delta_303320319
      _ = (2414878081842992 : ℤ) + 4065155885224 := congrArg (· + (4065155885224 : ℤ)) prefix_303058175
      _ = 2418943237728216 := rfl
  have prefix_303582463 : primes (303582463 : ℤ) = 2423019192776940 := by
    calc
      primes (303582463 : ℤ) = primes (303320319 : ℤ) + 4075955048724 := delta_303582463
      _ = (2418943237728216 : ℤ) + 4075955048724 := congrArg (· + (4075955048724 : ℤ)) prefix_303320319
      _ = 2423019192776940 := rfl
  have prefix_303844607 : primes (303844607 : ℤ) = 2427047643864894 := by
    calc
      primes (303844607 : ℤ) = primes (303582463 : ℤ) + 4028451087954 := delta_303844607
      _ = (2423019192776940 : ℤ) + 4028451087954 := congrArg (· + (4028451087954 : ℤ)) prefix_303582463
      _ = 2427047643864894 := rfl
  have prefix_304106751 : primes (304106751 : ℤ) = 2431119999745015 := by
    calc
      primes (304106751 : ℤ) = primes (303844607 : ℤ) + 4072355880121 := delta_304106751
      _ = (2427047643864894 : ℤ) + 4072355880121 := congrArg (· + (4072355880121 : ℤ)) prefix_303844607
      _ = 2431119999745015 := rfl
  have prefix_304368895 : primes (304368895 : ℤ) = 2435224474912078 := by
    calc
      primes (304368895 : ℤ) = primes (304106751 : ℤ) + 4104475167063 := delta_304368895
      _ = (2431119999745015 : ℤ) + 4104475167063 := congrArg (· + (4104475167063 : ℤ)) prefix_304106751
      _ = 2435224474912078 := rfl
  have prefix_304631039 : primes (304631039 : ℤ) = 2439336441659240 := by
    calc
      primes (304631039 : ℤ) = primes (304368895 : ℤ) + 4111966747162 := delta_304631039
      _ = (2435224474912078 : ℤ) + 4111966747162 := congrArg (· + (4111966747162 : ℤ)) prefix_304368895
      _ = 2439336441659240 := rfl
  have prefix_304893183 : primes (304893183 : ℤ) = 2443437015522569 := by
    calc
      primes (304893183 : ℤ) = primes (304631039 : ℤ) + 4100573863329 := delta_304893183
      _ = (2439336441659240 : ℤ) + 4100573863329 := congrArg (· + (4100573863329 : ℤ)) prefix_304631039
      _ = 2443437015522569 := rfl
  have prefix_305155327 : primes (305155327 : ℤ) = 2447547214864820 := by
    calc
      primes (305155327 : ℤ) = primes (304893183 : ℤ) + 4110199342251 := delta_305155327
      _ = (2443437015522569 : ℤ) + 4110199342251 := congrArg (· + (4110199342251 : ℤ)) prefix_304893183
      _ = 2447547214864820 := rfl
  have prefix_305417471 : primes (305417471 : ℤ) = 2451606920879816 := by
    calc
      primes (305417471 : ℤ) = primes (305155327 : ℤ) + 4059706014996 := delta_305417471
      _ = (2447547214864820 : ℤ) + 4059706014996 := congrArg (· + (4059706014996 : ℤ)) prefix_305155327
      _ = 2451606920879816 := rfl
  have prefix_305679615 : primes (305679615 : ℤ) = 2455727546976276 := by
    calc
      primes (305679615 : ℤ) = primes (305417471 : ℤ) + 4120626096460 := delta_305679615
      _ = (2451606920879816 : ℤ) + 4120626096460 := congrArg (· + (4120626096460 : ℤ)) prefix_305417471
      _ = 2455727546976276 := rfl
  have prefix_305941759 : primes (305941759 : ℤ) = 2459831829095187 := by
    calc
      primes (305941759 : ℤ) = primes (305679615 : ℤ) + 4104282118911 := delta_305941759
      _ = (2455727546976276 : ℤ) + 4104282118911 := congrArg (· + (4104282118911 : ℤ)) prefix_305679615
      _ = 2459831829095187 := rfl
  have prefix_306203903 : primes (306203903 : ℤ) = 2463953398816505 := by
    calc
      primes (306203903 : ℤ) = primes (305941759 : ℤ) + 4121569721318 := delta_306203903
      _ = (2459831829095187 : ℤ) + 4121569721318 := congrArg (· + (4121569721318 : ℤ)) prefix_305941759
      _ = 2463953398816505 := rfl
  have prefix_306466047 : primes (306466047 : ℤ) = 2468069006747832 := by
    calc
      primes (306466047 : ℤ) = primes (306203903 : ℤ) + 4115607931327 := delta_306466047
      _ = (2463953398816505 : ℤ) + 4115607931327 := congrArg (· + (4115607931327 : ℤ)) prefix_306203903
      _ = 2468069006747832 := rfl
  have prefix_306728191 : primes (306728191 : ℤ) = 2472170051794120 := by
    calc
      primes (306728191 : ℤ) = primes (306466047 : ℤ) + 4101045046288 := delta_306728191
      _ = (2468069006747832 : ℤ) + 4101045046288 := congrArg (· + (4101045046288 : ℤ)) prefix_306466047
      _ = 2472170051794120 := rfl
  have prefix_306990335 : primes (306990335 : ℤ) = 2476285649932520 := by
    calc
      primes (306990335 : ℤ) = primes (306728191 : ℤ) + 4115598138400 := delta_306990335
      _ = (2472170051794120 : ℤ) + 4115598138400 := congrArg (· + (4115598138400 : ℤ)) prefix_306728191
      _ = 2476285649932520 := rfl
  have prefix_307252479 : primes (307252479 : ℤ) = 2480422577241064 := by
    calc
      primes (307252479 : ℤ) = primes (306990335 : ℤ) + 4136927308544 := delta_307252479
      _ = (2476285649932520 : ℤ) + 4136927308544 := congrArg (· + (4136927308544 : ℤ)) prefix_306990335
      _ = 2480422577241064 := rfl
  have prefix_307514623 : primes (307514623 : ℤ) = 2484563651108352 := by
    calc
      primes (307514623 : ℤ) = primes (307252479 : ℤ) + 4141073867288 := delta_307514623
      _ = (2480422577241064 : ℤ) + 4141073867288 := congrArg (· + (4141073867288 : ℤ)) prefix_307252479
      _ = 2484563651108352 := rfl
  have prefix_307776767 : primes (307776767 : ℤ) = 2488663344403304 := by
    calc
      primes (307776767 : ℤ) = primes (307514623 : ℤ) + 4099693294952 := delta_307776767
      _ = (2484563651108352 : ℤ) + 4099693294952 := congrArg (· + (4099693294952 : ℤ)) prefix_307514623
      _ = 2488663344403304 := rfl
  have prefix_308038911 : primes (308038911 : ℤ) = 2492814266243015 := by
    calc
      primes (308038911 : ℤ) = primes (307776767 : ℤ) + 4150921839711 := delta_308038911
      _ = (2488663344403304 : ℤ) + 4150921839711 := congrArg (· + (4150921839711 : ℤ)) prefix_307776767
      _ = 2492814266243015 := rfl
  have prefix_308301055 : primes (308301055 : ℤ) = 2496992134894566 := by
    calc
      primes (308301055 : ℤ) = primes (308038911 : ℤ) + 4177868651551 := delta_308301055
      _ = (2492814266243015 : ℤ) + 4177868651551 := congrArg (· + (4177868651551 : ℤ)) prefix_308038911
      _ = 2496992134894566 := rfl
  exact prefix_308301055

#print axioms endpoint

end OMA.S_mo_212985.BitSieve.Certified.Legendre244ThirdPart003
