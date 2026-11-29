import SomaDaMascaraPrima
import Legendre244ThirdRows

namespace OMA.S_mo_212985.BitSieve.Certified.Legendre244ThirdPart006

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

private theorem delta_350506239 : primes (350506239 : ℤ) = primes (350244095 : ℤ) + 4652275819046 :=
  aggregate_segment (a := 350244095) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (350244095+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (350244095+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_350768383 : primes (350768383 : ℤ) = primes (350506239 : ℤ) + 4647337098850 :=
  aggregate_segment (a := 350506239) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (350506239+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (350506239+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_351030527 : primes (351030527 : ℤ) = primes (350768383 : ℤ) + 4673981119976 :=
  aggregate_segment (a := 350768383) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (350768383+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (350768383+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_351292671 : primes (351292671 : ℤ) = primes (351030527 : ℤ) + 4707322944905 :=
  aggregate_segment (a := 351030527) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (351030527+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (351030527+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_351554815 : primes (351554815 : ℤ) = primes (351292671 : ℤ) + 4658833351917 :=
  aggregate_segment (a := 351292671) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (351292671+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (351292671+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_351816959 : primes (351816959 : ℤ) = primes (351554815 : ℤ) + 4670745227425 :=
  aggregate_segment (a := 351554815) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (351554815+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (351554815+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_352079103 : primes (352079103 : ℤ) = primes (351816959 : ℤ) + 4661553559873 :=
  aggregate_segment (a := 351816959) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (351816959+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (351816959+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_352341247 : primes (352341247 : ℤ) = primes (352079103 : ℤ) + 4687913920198 :=
  aggregate_segment (a := 352079103) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (352079103+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (352079103+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_352603391 : primes (352603391 : ℤ) = primes (352341247 : ℤ) + 4751333740846 :=
  aggregate_segment (a := 352341247) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (352341247+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (352341247+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_352865535 : primes (352865535 : ℤ) = primes (352603391 : ℤ) + 4685727804204 :=
  aggregate_segment (a := 352603391) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (352603391+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (352603391+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_353127679 : primes (353127679 : ℤ) = primes (352865535 : ℤ) + 4702269259337 :=
  aggregate_segment (a := 352865535) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (352865535+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (352865535+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_353389823 : primes (353389823 : ℤ) = primes (353127679 : ℤ) + 4690208973825 :=
  aggregate_segment (a := 353127679) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (353127679+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (353127679+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_353651967 : primes (353651967 : ℤ) = primes (353389823 : ℤ) + 4686978869946 :=
  aggregate_segment (a := 353389823) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (353389823+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (353389823+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_353914111 : primes (353914111 : ℤ) = primes (353651967 : ℤ) + 4733967599829 :=
  aggregate_segment (a := 353651967) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (353651967+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (353651967+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_354176255 : primes (354176255 : ℤ) = primes (353914111 : ℤ) + 4731106238417 :=
  aggregate_segment (a := 353914111) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (353914111+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (353914111+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_354438399 : primes (354438399 : ℤ) = primes (354176255 : ℤ) + 4741346476182 :=
  aggregate_segment (a := 354176255) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (354176255+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (354176255+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_354700543 : primes (354700543 : ℤ) = primes (354438399 : ℤ) + 4705142603882 :=
  aggregate_segment (a := 354438399) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (354438399+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (354438399+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_354962687 : primes (354962687 : ℤ) = primes (354700543 : ℤ) + 4710393825157 :=
  aggregate_segment (a := 354700543) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (354700543+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (354700543+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_355224831 : primes (355224831 : ℤ) = primes (354962687 : ℤ) + 4735878065949 :=
  aggregate_segment (a := 354962687) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (354962687+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (354962687+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_355486975 : primes (355486975 : ℤ) = primes (355224831 : ℤ) + 4736885202160 :=
  aggregate_segment (a := 355224831) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (355224831+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (355224831+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_355749119 : primes (355749119 : ℤ) = primes (355486975 : ℤ) + 4719755971034 :=
  aggregate_segment (a := 355486975) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (355486975+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (355486975+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_356011263 : primes (356011263 : ℤ) = primes (355749119 : ℤ) + 4742456418008 :=
  aggregate_segment (a := 355749119) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (355749119+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (355749119+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_356273407 : primes (356273407 : ℤ) = primes (356011263 : ℤ) + 4759480874480 :=
  aggregate_segment (a := 356011263) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (356011263+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (356011263+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_356535551 : primes (356535551 : ℤ) = primes (356273407 : ℤ) + 4743747703922 :=
  aggregate_segment (a := 356273407) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (356273407+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (356273407+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_356797695 : primes (356797695 : ℤ) = primes (356535551 : ℤ) + 4752584648857 :=
  aggregate_segment (a := 356535551) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (356535551+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (356535551+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_357059839 : primes (357059839 : ℤ) = primes (356797695 : ℤ) + 4714668737093 :=
  aggregate_segment (a := 356797695) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (356797695+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (356797695+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_357321983 : primes (357321983 : ℤ) = primes (357059839 : ℤ) + 4758846703977 :=
  aggregate_segment (a := 357059839) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (357059839+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (357059839+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_357584127 : primes (357584127 : ℤ) = primes (357321983 : ℤ) + 4756984317572 :=
  aggregate_segment (a := 357321983) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (357321983+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (357321983+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_357846271 : primes (357846271 : ℤ) = primes (357584127 : ℤ) + 4754032673070 :=
  aggregate_segment (a := 357584127) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (357584127+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (357584127+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_358108415 : primes (358108415 : ℤ) = primes (357846271 : ℤ) + 4779355932205 :=
  aggregate_segment (a := 357846271) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (357846271+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (357846271+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_358370559 : primes (358370559 : ℤ) = primes (358108415 : ℤ) + 4754912437803 :=
  aggregate_segment (a := 358108415) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (358108415+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (358108415+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_358632703 : primes (358632703 : ℤ) = primes (358370559 : ℤ) + 4757682317961 :=
  aggregate_segment (a := 358370559) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (358370559+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (358370559+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_358894847 : primes (358894847 : ℤ) = primes (358632703 : ℤ) + 4785554655665 :=
  aggregate_segment (a := 358632703) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (358632703+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (358632703+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_359156991 : primes (359156991 : ℤ) = primes (358894847 : ℤ) + 4797293334502 :=
  aggregate_segment (a := 358894847) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (358894847+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (358894847+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_359419135 : primes (359419135 : ℤ) = primes (359156991 : ℤ) + 4781044427691 :=
  aggregate_segment (a := 359156991) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (359156991+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (359156991+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_359681279 : primes (359681279 : ℤ) = primes (359419135 : ℤ) + 4743179564992 :=
  aggregate_segment (a := 359419135) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (359419135+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (359419135+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_359943423 : primes (359943423 : ℤ) = primes (359681279 : ℤ) + 4797733063266 :=
  aggregate_segment (a := 359681279) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (359681279+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (359681279+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_360205567 : primes (360205567 : ℤ) = primes (359943423 : ℤ) + 4733899873355 :=
  aggregate_segment (a := 359943423) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (359943423+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (359943423+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_360467711 : primes (360467711 : ℤ) = primes (360205567 : ℤ) + 4754284446538 :=
  aggregate_segment (a := 360205567) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (360205567+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (360205567+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_360729855 : primes (360729855 : ℤ) = primes (360467711 : ℤ) + 4802089313087 :=
  aggregate_segment (a := 360467711) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (360467711+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (360467711+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_360991999 : primes (360991999 : ℤ) = primes (360729855 : ℤ) + 4816766058734 :=
  aggregate_segment (a := 360729855) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (360729855+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (360729855+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_361254143 : primes (361254143 : ℤ) = primes (360991999 : ℤ) + 4805457297061 :=
  aggregate_segment (a := 360991999) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (360991999+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (360991999+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_361516287 : primes (361516287 : ℤ) = primes (361254143 : ℤ) + 4819070534623 :=
  aggregate_segment (a := 361254143) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (361254143+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (361254143+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_361778431 : primes (361778431 : ℤ) = primes (361516287 : ℤ) + 4833778833180 :=
  aggregate_segment (a := 361516287) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (361516287+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (361516287+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_362040575 : primes (362040575 : ℤ) = primes (361778431 : ℤ) + 4785897682898 :=
  aggregate_segment (a := 361778431) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (361778431+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (361778431+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_362302719 : primes (362302719 : ℤ) = primes (362040575 : ℤ) + 4853102776892 :=
  aggregate_segment (a := 362040575) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (362040575+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (362040575+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_362564863 : primes (362564863 : ℤ) = primes (362302719 : ℤ) + 4815298288758 :=
  aggregate_segment (a := 362302719) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (362302719+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (362302719+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_362827007 : primes (362827007 : ℤ) = primes (362564863 : ℤ) + 4800646208558 :=
  aggregate_segment (a := 362564863) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (362564863+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (362564863+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_363089151 : primes (363089151 : ℤ) = primes (362827007 : ℤ) + 4839318942037 :=
  aggregate_segment (a := 362827007) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (362827007+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (362827007+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_363351295 : primes (363351295 : ℤ) = primes (363089151 : ℤ) + 4858791863241 :=
  aggregate_segment (a := 363089151) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (363089151+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (363089151+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_363613439 : primes (363613439 : ℤ) = primes (363351295 : ℤ) + 4828856862557 :=
  aggregate_segment (a := 363351295) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (363351295+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (363351295+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_363875583 : primes (363875583 : ℤ) = primes (363613439 : ℤ) + 4845805803026 :=
  aggregate_segment (a := 363613439) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (363613439+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (363613439+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_364137727 : primes (364137727 : ℤ) = primes (363875583 : ℤ) + 4832923901869 :=
  aggregate_segment (a := 363875583) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (363875583+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (363875583+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_364399871 : primes (364399871 : ℤ) = primes (364137727 : ℤ) + 4839673992136 :=
  aggregate_segment (a := 364137727) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (364137727+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (364137727+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_364662015 : primes (364662015 : ℤ) = primes (364399871 : ℤ) + 4818374675168 :=
  aggregate_segment (a := 364399871) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (364399871+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (364399871+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_364924159 : primes (364924159 : ℤ) = primes (364662015 : ℤ) + 4833511042122 :=
  aggregate_segment (a := 364662015) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (364662015+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (364662015+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_365186303 : primes (365186303 : ℤ) = primes (364924159 : ℤ) + 4892836835183 :=
  aggregate_segment (a := 364924159) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (364924159+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (364924159+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_365448447 : primes (365448447 : ℤ) = primes (365186303 : ℤ) + 4864942042003 :=
  aggregate_segment (a := 365186303) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (365186303+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (365186303+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_365710591 : primes (365710591 : ℤ) = primes (365448447 : ℤ) + 4874630100576 :=
  aggregate_segment (a := 365448447) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (365448447+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (365448447+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_365972735 : primes (365972735 : ℤ) = primes (365710591 : ℤ) + 4837517694477 :=
  aggregate_segment (a := 365710591) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (365710591+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (365710591+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_366234879 : primes (366234879 : ℤ) = primes (365972735 : ℤ) + 4903218673347 :=
  aggregate_segment (a := 365972735) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (365972735+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (365972735+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_366497023 : primes (366497023 : ℤ) = primes (366234879 : ℤ) + 4886591773206 :=
  aggregate_segment (a := 366234879) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (366234879+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (366234879+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_366759167 : primes (366759167 : ℤ) = primes (366497023 : ℤ) + 4868086525026 :=
  aggregate_segment (a := 366497023) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (366497023+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (366497023+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_367021311 : primes (367021311 : ℤ) = primes (366759167 : ℤ) + 4882939104649 :=
  aggregate_segment (a := 366759167) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (366759167+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (366759167+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_367283455 : primes (367283455 : ℤ) = primes (367021311 : ℤ) + 4871745543897 :=
  aggregate_segment (a := 367021311) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (367021311+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (367021311+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_367545599 : primes (367545599 : ℤ) = primes (367283455 : ℤ) + 4905349413935 :=
  aggregate_segment (a := 367283455) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (367283455+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (367283455+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_367807743 : primes (367807743 : ℤ) = primes (367545599 : ℤ) + 4902230090017 :=
  aggregate_segment (a := 367545599) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (367545599+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (367545599+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_368069887 : primes (368069887 : ℤ) = primes (367807743 : ℤ) + 4874822903349 :=
  aggregate_segment (a := 367807743) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (367807743+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (367807743+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_368332031 : primes (368332031 : ℤ) = primes (368069887 : ℤ) + 4855092423090 :=
  aggregate_segment (a := 368069887) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (368069887+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (368069887+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_368594175 : primes (368594175 : ℤ) = primes (368332031 : ℤ) + 4896137492542 :=
  aggregate_segment (a := 368332031) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (368332031+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (368332031+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_368856319 : primes (368856319 : ℤ) = primes (368594175 : ℤ) + 4903307718518 :=
  aggregate_segment (a := 368594175) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (368594175+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (368594175+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_369118463 : primes (369118463 : ℤ) = primes (368856319 : ℤ) + 4886865041986 :=
  aggregate_segment (a := 368856319) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (368856319+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (368856319+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_369380607 : primes (369380607 : ℤ) = primes (369118463 : ℤ) + 4888863903796 :=
  aggregate_segment (a := 369118463) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (369118463+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (369118463+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_369642751 : primes (369642751 : ℤ) = primes (369380607 : ℤ) + 4892697212345 :=
  aggregate_segment (a := 369380607) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (369380607+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (369380607+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_369904895 : primes (369904895 : ℤ) = primes (369642751 : ℤ) + 4948321673926 :=
  aggregate_segment (a := 369642751) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (369642751+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (369642751+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_370167039 : primes (370167039 : ℤ) = primes (369904895 : ℤ) + 4904088010857 :=
  aggregate_segment (a := 369904895) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (369904895+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (369904895+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_370429183 : primes (370429183 : ℤ) = primes (370167039 : ℤ) + 4892371713554 :=
  aggregate_segment (a := 370167039) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (370167039+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (370167039+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_370691327 : primes (370691327 : ℤ) = primes (370429183 : ℤ) + 4915108248746 :=
  aggregate_segment (a := 370429183) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (370429183+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (370429183+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_370953471 : primes (370953471 : ℤ) = primes (370691327 : ℤ) + 4884845273815 :=
  aggregate_segment (a := 370691327) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (370691327+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (370691327+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_371215615 : primes (371215615 : ℤ) = primes (370953471 : ℤ) + 4948781853994 :=
  aggregate_segment (a := 370953471) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (370953471+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (370953471+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

theorem endpoint (anchor : primes (350244095 : ℤ) = 3201055498385839) : primes (371215615 : ℤ) = 3584824953532535 := by
  have prefix_350506239 : primes (350506239 : ℤ) = 3205707774204885 := by
    calc
      primes (350506239 : ℤ) = primes (350244095 : ℤ) + 4652275819046 := delta_350506239
      _ = (3201055498385839 : ℤ) + 4652275819046 := congrArg (· + (4652275819046 : ℤ)) anchor
      _ = 3205707774204885 := rfl
  have prefix_350768383 : primes (350768383 : ℤ) = 3210355111303735 := by
    calc
      primes (350768383 : ℤ) = primes (350506239 : ℤ) + 4647337098850 := delta_350768383
      _ = (3205707774204885 : ℤ) + 4647337098850 := congrArg (· + (4647337098850 : ℤ)) prefix_350506239
      _ = 3210355111303735 := rfl
  have prefix_351030527 : primes (351030527 : ℤ) = 3215029092423711 := by
    calc
      primes (351030527 : ℤ) = primes (350768383 : ℤ) + 4673981119976 := delta_351030527
      _ = (3210355111303735 : ℤ) + 4673981119976 := congrArg (· + (4673981119976 : ℤ)) prefix_350768383
      _ = 3215029092423711 := rfl
  have prefix_351292671 : primes (351292671 : ℤ) = 3219736415368616 := by
    calc
      primes (351292671 : ℤ) = primes (351030527 : ℤ) + 4707322944905 := delta_351292671
      _ = (3215029092423711 : ℤ) + 4707322944905 := congrArg (· + (4707322944905 : ℤ)) prefix_351030527
      _ = 3219736415368616 := rfl
  have prefix_351554815 : primes (351554815 : ℤ) = 3224395248720533 := by
    calc
      primes (351554815 : ℤ) = primes (351292671 : ℤ) + 4658833351917 := delta_351554815
      _ = (3219736415368616 : ℤ) + 4658833351917 := congrArg (· + (4658833351917 : ℤ)) prefix_351292671
      _ = 3224395248720533 := rfl
  have prefix_351816959 : primes (351816959 : ℤ) = 3229065993947958 := by
    calc
      primes (351816959 : ℤ) = primes (351554815 : ℤ) + 4670745227425 := delta_351816959
      _ = (3224395248720533 : ℤ) + 4670745227425 := congrArg (· + (4670745227425 : ℤ)) prefix_351554815
      _ = 3229065993947958 := rfl
  have prefix_352079103 : primes (352079103 : ℤ) = 3233727547507831 := by
    calc
      primes (352079103 : ℤ) = primes (351816959 : ℤ) + 4661553559873 := delta_352079103
      _ = (3229065993947958 : ℤ) + 4661553559873 := congrArg (· + (4661553559873 : ℤ)) prefix_351816959
      _ = 3233727547507831 := rfl
  have prefix_352341247 : primes (352341247 : ℤ) = 3238415461428029 := by
    calc
      primes (352341247 : ℤ) = primes (352079103 : ℤ) + 4687913920198 := delta_352341247
      _ = (3233727547507831 : ℤ) + 4687913920198 := congrArg (· + (4687913920198 : ℤ)) prefix_352079103
      _ = 3238415461428029 := rfl
  have prefix_352603391 : primes (352603391 : ℤ) = 3243166795168875 := by
    calc
      primes (352603391 : ℤ) = primes (352341247 : ℤ) + 4751333740846 := delta_352603391
      _ = (3238415461428029 : ℤ) + 4751333740846 := congrArg (· + (4751333740846 : ℤ)) prefix_352341247
      _ = 3243166795168875 := rfl
  have prefix_352865535 : primes (352865535 : ℤ) = 3247852522973079 := by
    calc
      primes (352865535 : ℤ) = primes (352603391 : ℤ) + 4685727804204 := delta_352865535
      _ = (3243166795168875 : ℤ) + 4685727804204 := congrArg (· + (4685727804204 : ℤ)) prefix_352603391
      _ = 3247852522973079 := rfl
  have prefix_353127679 : primes (353127679 : ℤ) = 3252554792232416 := by
    calc
      primes (353127679 : ℤ) = primes (352865535 : ℤ) + 4702269259337 := delta_353127679
      _ = (3247852522973079 : ℤ) + 4702269259337 := congrArg (· + (4702269259337 : ℤ)) prefix_352865535
      _ = 3252554792232416 := rfl
  have prefix_353389823 : primes (353389823 : ℤ) = 3257245001206241 := by
    calc
      primes (353389823 : ℤ) = primes (353127679 : ℤ) + 4690208973825 := delta_353389823
      _ = (3252554792232416 : ℤ) + 4690208973825 := congrArg (· + (4690208973825 : ℤ)) prefix_353127679
      _ = 3257245001206241 := rfl
  have prefix_353651967 : primes (353651967 : ℤ) = 3261931980076187 := by
    calc
      primes (353651967 : ℤ) = primes (353389823 : ℤ) + 4686978869946 := delta_353651967
      _ = (3257245001206241 : ℤ) + 4686978869946 := congrArg (· + (4686978869946 : ℤ)) prefix_353389823
      _ = 3261931980076187 := rfl
  have prefix_353914111 : primes (353914111 : ℤ) = 3266665947676016 := by
    calc
      primes (353914111 : ℤ) = primes (353651967 : ℤ) + 4733967599829 := delta_353914111
      _ = (3261931980076187 : ℤ) + 4733967599829 := congrArg (· + (4733967599829 : ℤ)) prefix_353651967
      _ = 3266665947676016 := rfl
  have prefix_354176255 : primes (354176255 : ℤ) = 3271397053914433 := by
    calc
      primes (354176255 : ℤ) = primes (353914111 : ℤ) + 4731106238417 := delta_354176255
      _ = (3266665947676016 : ℤ) + 4731106238417 := congrArg (· + (4731106238417 : ℤ)) prefix_353914111
      _ = 3271397053914433 := rfl
  have prefix_354438399 : primes (354438399 : ℤ) = 3276138400390615 := by
    calc
      primes (354438399 : ℤ) = primes (354176255 : ℤ) + 4741346476182 := delta_354438399
      _ = (3271397053914433 : ℤ) + 4741346476182 := congrArg (· + (4741346476182 : ℤ)) prefix_354176255
      _ = 3276138400390615 := rfl
  have prefix_354700543 : primes (354700543 : ℤ) = 3280843542994497 := by
    calc
      primes (354700543 : ℤ) = primes (354438399 : ℤ) + 4705142603882 := delta_354700543
      _ = (3276138400390615 : ℤ) + 4705142603882 := congrArg (· + (4705142603882 : ℤ)) prefix_354438399
      _ = 3280843542994497 := rfl
  have prefix_354962687 : primes (354962687 : ℤ) = 3285553936819654 := by
    calc
      primes (354962687 : ℤ) = primes (354700543 : ℤ) + 4710393825157 := delta_354962687
      _ = (3280843542994497 : ℤ) + 4710393825157 := congrArg (· + (4710393825157 : ℤ)) prefix_354700543
      _ = 3285553936819654 := rfl
  have prefix_355224831 : primes (355224831 : ℤ) = 3290289814885603 := by
    calc
      primes (355224831 : ℤ) = primes (354962687 : ℤ) + 4735878065949 := delta_355224831
      _ = (3285553936819654 : ℤ) + 4735878065949 := congrArg (· + (4735878065949 : ℤ)) prefix_354962687
      _ = 3290289814885603 := rfl
  have prefix_355486975 : primes (355486975 : ℤ) = 3295026700087763 := by
    calc
      primes (355486975 : ℤ) = primes (355224831 : ℤ) + 4736885202160 := delta_355486975
      _ = (3290289814885603 : ℤ) + 4736885202160 := congrArg (· + (4736885202160 : ℤ)) prefix_355224831
      _ = 3295026700087763 := rfl
  have prefix_355749119 : primes (355749119 : ℤ) = 3299746456058797 := by
    calc
      primes (355749119 : ℤ) = primes (355486975 : ℤ) + 4719755971034 := delta_355749119
      _ = (3295026700087763 : ℤ) + 4719755971034 := congrArg (· + (4719755971034 : ℤ)) prefix_355486975
      _ = 3299746456058797 := rfl
  have prefix_356011263 : primes (356011263 : ℤ) = 3304488912476805 := by
    calc
      primes (356011263 : ℤ) = primes (355749119 : ℤ) + 4742456418008 := delta_356011263
      _ = (3299746456058797 : ℤ) + 4742456418008 := congrArg (· + (4742456418008 : ℤ)) prefix_355749119
      _ = 3304488912476805 := rfl
  have prefix_356273407 : primes (356273407 : ℤ) = 3309248393351285 := by
    calc
      primes (356273407 : ℤ) = primes (356011263 : ℤ) + 4759480874480 := delta_356273407
      _ = (3304488912476805 : ℤ) + 4759480874480 := congrArg (· + (4759480874480 : ℤ)) prefix_356011263
      _ = 3309248393351285 := rfl
  have prefix_356535551 : primes (356535551 : ℤ) = 3313992141055207 := by
    calc
      primes (356535551 : ℤ) = primes (356273407 : ℤ) + 4743747703922 := delta_356535551
      _ = (3309248393351285 : ℤ) + 4743747703922 := congrArg (· + (4743747703922 : ℤ)) prefix_356273407
      _ = 3313992141055207 := rfl
  have prefix_356797695 : primes (356797695 : ℤ) = 3318744725704064 := by
    calc
      primes (356797695 : ℤ) = primes (356535551 : ℤ) + 4752584648857 := delta_356797695
      _ = (3313992141055207 : ℤ) + 4752584648857 := congrArg (· + (4752584648857 : ℤ)) prefix_356535551
      _ = 3318744725704064 := rfl
  have prefix_357059839 : primes (357059839 : ℤ) = 3323459394441157 := by
    calc
      primes (357059839 : ℤ) = primes (356797695 : ℤ) + 4714668737093 := delta_357059839
      _ = (3318744725704064 : ℤ) + 4714668737093 := congrArg (· + (4714668737093 : ℤ)) prefix_356797695
      _ = 3323459394441157 := rfl
  have prefix_357321983 : primes (357321983 : ℤ) = 3328218241145134 := by
    calc
      primes (357321983 : ℤ) = primes (357059839 : ℤ) + 4758846703977 := delta_357321983
      _ = (3323459394441157 : ℤ) + 4758846703977 := congrArg (· + (4758846703977 : ℤ)) prefix_357059839
      _ = 3328218241145134 := rfl
  have prefix_357584127 : primes (357584127 : ℤ) = 3332975225462706 := by
    calc
      primes (357584127 : ℤ) = primes (357321983 : ℤ) + 4756984317572 := delta_357584127
      _ = (3328218241145134 : ℤ) + 4756984317572 := congrArg (· + (4756984317572 : ℤ)) prefix_357321983
      _ = 3332975225462706 := rfl
  have prefix_357846271 : primes (357846271 : ℤ) = 3337729258135776 := by
    calc
      primes (357846271 : ℤ) = primes (357584127 : ℤ) + 4754032673070 := delta_357846271
      _ = (3332975225462706 : ℤ) + 4754032673070 := congrArg (· + (4754032673070 : ℤ)) prefix_357584127
      _ = 3337729258135776 := rfl
  have prefix_358108415 : primes (358108415 : ℤ) = 3342508614067981 := by
    calc
      primes (358108415 : ℤ) = primes (357846271 : ℤ) + 4779355932205 := delta_358108415
      _ = (3337729258135776 : ℤ) + 4779355932205 := congrArg (· + (4779355932205 : ℤ)) prefix_357846271
      _ = 3342508614067981 := rfl
  have prefix_358370559 : primes (358370559 : ℤ) = 3347263526505784 := by
    calc
      primes (358370559 : ℤ) = primes (358108415 : ℤ) + 4754912437803 := delta_358370559
      _ = (3342508614067981 : ℤ) + 4754912437803 := congrArg (· + (4754912437803 : ℤ)) prefix_358108415
      _ = 3347263526505784 := rfl
  have prefix_358632703 : primes (358632703 : ℤ) = 3352021208823745 := by
    calc
      primes (358632703 : ℤ) = primes (358370559 : ℤ) + 4757682317961 := delta_358632703
      _ = (3347263526505784 : ℤ) + 4757682317961 := congrArg (· + (4757682317961 : ℤ)) prefix_358370559
      _ = 3352021208823745 := rfl
  have prefix_358894847 : primes (358894847 : ℤ) = 3356806763479410 := by
    calc
      primes (358894847 : ℤ) = primes (358632703 : ℤ) + 4785554655665 := delta_358894847
      _ = (3352021208823745 : ℤ) + 4785554655665 := congrArg (· + (4785554655665 : ℤ)) prefix_358632703
      _ = 3356806763479410 := rfl
  have prefix_359156991 : primes (359156991 : ℤ) = 3361604056813912 := by
    calc
      primes (359156991 : ℤ) = primes (358894847 : ℤ) + 4797293334502 := delta_359156991
      _ = (3356806763479410 : ℤ) + 4797293334502 := congrArg (· + (4797293334502 : ℤ)) prefix_358894847
      _ = 3361604056813912 := rfl
  have prefix_359419135 : primes (359419135 : ℤ) = 3366385101241603 := by
    calc
      primes (359419135 : ℤ) = primes (359156991 : ℤ) + 4781044427691 := delta_359419135
      _ = (3361604056813912 : ℤ) + 4781044427691 := congrArg (· + (4781044427691 : ℤ)) prefix_359156991
      _ = 3366385101241603 := rfl
  have prefix_359681279 : primes (359681279 : ℤ) = 3371128280806595 := by
    calc
      primes (359681279 : ℤ) = primes (359419135 : ℤ) + 4743179564992 := delta_359681279
      _ = (3366385101241603 : ℤ) + 4743179564992 := congrArg (· + (4743179564992 : ℤ)) prefix_359419135
      _ = 3371128280806595 := rfl
  have prefix_359943423 : primes (359943423 : ℤ) = 3375926013869861 := by
    calc
      primes (359943423 : ℤ) = primes (359681279 : ℤ) + 4797733063266 := delta_359943423
      _ = (3371128280806595 : ℤ) + 4797733063266 := congrArg (· + (4797733063266 : ℤ)) prefix_359681279
      _ = 3375926013869861 := rfl
  have prefix_360205567 : primes (360205567 : ℤ) = 3380659913743216 := by
    calc
      primes (360205567 : ℤ) = primes (359943423 : ℤ) + 4733899873355 := delta_360205567
      _ = (3375926013869861 : ℤ) + 4733899873355 := congrArg (· + (4733899873355 : ℤ)) prefix_359943423
      _ = 3380659913743216 := rfl
  have prefix_360467711 : primes (360467711 : ℤ) = 3385414198189754 := by
    calc
      primes (360467711 : ℤ) = primes (360205567 : ℤ) + 4754284446538 := delta_360467711
      _ = (3380659913743216 : ℤ) + 4754284446538 := congrArg (· + (4754284446538 : ℤ)) prefix_360205567
      _ = 3385414198189754 := rfl
  have prefix_360729855 : primes (360729855 : ℤ) = 3390216287502841 := by
    calc
      primes (360729855 : ℤ) = primes (360467711 : ℤ) + 4802089313087 := delta_360729855
      _ = (3385414198189754 : ℤ) + 4802089313087 := congrArg (· + (4802089313087 : ℤ)) prefix_360467711
      _ = 3390216287502841 := rfl
  have prefix_360991999 : primes (360991999 : ℤ) = 3395033053561575 := by
    calc
      primes (360991999 : ℤ) = primes (360729855 : ℤ) + 4816766058734 := delta_360991999
      _ = (3390216287502841 : ℤ) + 4816766058734 := congrArg (· + (4816766058734 : ℤ)) prefix_360729855
      _ = 3395033053561575 := rfl
  have prefix_361254143 : primes (361254143 : ℤ) = 3399838510858636 := by
    calc
      primes (361254143 : ℤ) = primes (360991999 : ℤ) + 4805457297061 := delta_361254143
      _ = (3395033053561575 : ℤ) + 4805457297061 := congrArg (· + (4805457297061 : ℤ)) prefix_360991999
      _ = 3399838510858636 := rfl
  have prefix_361516287 : primes (361516287 : ℤ) = 3404657581393259 := by
    calc
      primes (361516287 : ℤ) = primes (361254143 : ℤ) + 4819070534623 := delta_361516287
      _ = (3399838510858636 : ℤ) + 4819070534623 := congrArg (· + (4819070534623 : ℤ)) prefix_361254143
      _ = 3404657581393259 := rfl
  have prefix_361778431 : primes (361778431 : ℤ) = 3409491360226439 := by
    calc
      primes (361778431 : ℤ) = primes (361516287 : ℤ) + 4833778833180 := delta_361778431
      _ = (3404657581393259 : ℤ) + 4833778833180 := congrArg (· + (4833778833180 : ℤ)) prefix_361516287
      _ = 3409491360226439 := rfl
  have prefix_362040575 : primes (362040575 : ℤ) = 3414277257909337 := by
    calc
      primes (362040575 : ℤ) = primes (361778431 : ℤ) + 4785897682898 := delta_362040575
      _ = (3409491360226439 : ℤ) + 4785897682898 := congrArg (· + (4785897682898 : ℤ)) prefix_361778431
      _ = 3414277257909337 := rfl
  have prefix_362302719 : primes (362302719 : ℤ) = 3419130360686229 := by
    calc
      primes (362302719 : ℤ) = primes (362040575 : ℤ) + 4853102776892 := delta_362302719
      _ = (3414277257909337 : ℤ) + 4853102776892 := congrArg (· + (4853102776892 : ℤ)) prefix_362040575
      _ = 3419130360686229 := rfl
  have prefix_362564863 : primes (362564863 : ℤ) = 3423945658974987 := by
    calc
      primes (362564863 : ℤ) = primes (362302719 : ℤ) + 4815298288758 := delta_362564863
      _ = (3419130360686229 : ℤ) + 4815298288758 := congrArg (· + (4815298288758 : ℤ)) prefix_362302719
      _ = 3423945658974987 := rfl
  have prefix_362827007 : primes (362827007 : ℤ) = 3428746305183545 := by
    calc
      primes (362827007 : ℤ) = primes (362564863 : ℤ) + 4800646208558 := delta_362827007
      _ = (3423945658974987 : ℤ) + 4800646208558 := congrArg (· + (4800646208558 : ℤ)) prefix_362564863
      _ = 3428746305183545 := rfl
  have prefix_363089151 : primes (363089151 : ℤ) = 3433585624125582 := by
    calc
      primes (363089151 : ℤ) = primes (362827007 : ℤ) + 4839318942037 := delta_363089151
      _ = (3428746305183545 : ℤ) + 4839318942037 := congrArg (· + (4839318942037 : ℤ)) prefix_362827007
      _ = 3433585624125582 := rfl
  have prefix_363351295 : primes (363351295 : ℤ) = 3438444415988823 := by
    calc
      primes (363351295 : ℤ) = primes (363089151 : ℤ) + 4858791863241 := delta_363351295
      _ = (3433585624125582 : ℤ) + 4858791863241 := congrArg (· + (4858791863241 : ℤ)) prefix_363089151
      _ = 3438444415988823 := rfl
  have prefix_363613439 : primes (363613439 : ℤ) = 3443273272851380 := by
    calc
      primes (363613439 : ℤ) = primes (363351295 : ℤ) + 4828856862557 := delta_363613439
      _ = (3438444415988823 : ℤ) + 4828856862557 := congrArg (· + (4828856862557 : ℤ)) prefix_363351295
      _ = 3443273272851380 := rfl
  have prefix_363875583 : primes (363875583 : ℤ) = 3448119078654406 := by
    calc
      primes (363875583 : ℤ) = primes (363613439 : ℤ) + 4845805803026 := delta_363875583
      _ = (3443273272851380 : ℤ) + 4845805803026 := congrArg (· + (4845805803026 : ℤ)) prefix_363613439
      _ = 3448119078654406 := rfl
  have prefix_364137727 : primes (364137727 : ℤ) = 3452952002556275 := by
    calc
      primes (364137727 : ℤ) = primes (363875583 : ℤ) + 4832923901869 := delta_364137727
      _ = (3448119078654406 : ℤ) + 4832923901869 := congrArg (· + (4832923901869 : ℤ)) prefix_363875583
      _ = 3452952002556275 := rfl
  have prefix_364399871 : primes (364399871 : ℤ) = 3457791676548411 := by
    calc
      primes (364399871 : ℤ) = primes (364137727 : ℤ) + 4839673992136 := delta_364399871
      _ = (3452952002556275 : ℤ) + 4839673992136 := congrArg (· + (4839673992136 : ℤ)) prefix_364137727
      _ = 3457791676548411 := rfl
  have prefix_364662015 : primes (364662015 : ℤ) = 3462610051223579 := by
    calc
      primes (364662015 : ℤ) = primes (364399871 : ℤ) + 4818374675168 := delta_364662015
      _ = (3457791676548411 : ℤ) + 4818374675168 := congrArg (· + (4818374675168 : ℤ)) prefix_364399871
      _ = 3462610051223579 := rfl
  have prefix_364924159 : primes (364924159 : ℤ) = 3467443562265701 := by
    calc
      primes (364924159 : ℤ) = primes (364662015 : ℤ) + 4833511042122 := delta_364924159
      _ = (3462610051223579 : ℤ) + 4833511042122 := congrArg (· + (4833511042122 : ℤ)) prefix_364662015
      _ = 3467443562265701 := rfl
  have prefix_365186303 : primes (365186303 : ℤ) = 3472336399100884 := by
    calc
      primes (365186303 : ℤ) = primes (364924159 : ℤ) + 4892836835183 := delta_365186303
      _ = (3467443562265701 : ℤ) + 4892836835183 := congrArg (· + (4892836835183 : ℤ)) prefix_364924159
      _ = 3472336399100884 := rfl
  have prefix_365448447 : primes (365448447 : ℤ) = 3477201341142887 := by
    calc
      primes (365448447 : ℤ) = primes (365186303 : ℤ) + 4864942042003 := delta_365448447
      _ = (3472336399100884 : ℤ) + 4864942042003 := congrArg (· + (4864942042003 : ℤ)) prefix_365186303
      _ = 3477201341142887 := rfl
  have prefix_365710591 : primes (365710591 : ℤ) = 3482075971243463 := by
    calc
      primes (365710591 : ℤ) = primes (365448447 : ℤ) + 4874630100576 := delta_365710591
      _ = (3477201341142887 : ℤ) + 4874630100576 := congrArg (· + (4874630100576 : ℤ)) prefix_365448447
      _ = 3482075971243463 := rfl
  have prefix_365972735 : primes (365972735 : ℤ) = 3486913488937940 := by
    calc
      primes (365972735 : ℤ) = primes (365710591 : ℤ) + 4837517694477 := delta_365972735
      _ = (3482075971243463 : ℤ) + 4837517694477 := congrArg (· + (4837517694477 : ℤ)) prefix_365710591
      _ = 3486913488937940 := rfl
  have prefix_366234879 : primes (366234879 : ℤ) = 3491816707611287 := by
    calc
      primes (366234879 : ℤ) = primes (365972735 : ℤ) + 4903218673347 := delta_366234879
      _ = (3486913488937940 : ℤ) + 4903218673347 := congrArg (· + (4903218673347 : ℤ)) prefix_365972735
      _ = 3491816707611287 := rfl
  have prefix_366497023 : primes (366497023 : ℤ) = 3496703299384493 := by
    calc
      primes (366497023 : ℤ) = primes (366234879 : ℤ) + 4886591773206 := delta_366497023
      _ = (3491816707611287 : ℤ) + 4886591773206 := congrArg (· + (4886591773206 : ℤ)) prefix_366234879
      _ = 3496703299384493 := rfl
  have prefix_366759167 : primes (366759167 : ℤ) = 3501571385909519 := by
    calc
      primes (366759167 : ℤ) = primes (366497023 : ℤ) + 4868086525026 := delta_366759167
      _ = (3496703299384493 : ℤ) + 4868086525026 := congrArg (· + (4868086525026 : ℤ)) prefix_366497023
      _ = 3501571385909519 := rfl
  have prefix_367021311 : primes (367021311 : ℤ) = 3506454325014168 := by
    calc
      primes (367021311 : ℤ) = primes (366759167 : ℤ) + 4882939104649 := delta_367021311
      _ = (3501571385909519 : ℤ) + 4882939104649 := congrArg (· + (4882939104649 : ℤ)) prefix_366759167
      _ = 3506454325014168 := rfl
  have prefix_367283455 : primes (367283455 : ℤ) = 3511326070558065 := by
    calc
      primes (367283455 : ℤ) = primes (367021311 : ℤ) + 4871745543897 := delta_367283455
      _ = (3506454325014168 : ℤ) + 4871745543897 := congrArg (· + (4871745543897 : ℤ)) prefix_367021311
      _ = 3511326070558065 := rfl
  have prefix_367545599 : primes (367545599 : ℤ) = 3516231419972000 := by
    calc
      primes (367545599 : ℤ) = primes (367283455 : ℤ) + 4905349413935 := delta_367545599
      _ = (3511326070558065 : ℤ) + 4905349413935 := congrArg (· + (4905349413935 : ℤ)) prefix_367283455
      _ = 3516231419972000 := rfl
  have prefix_367807743 : primes (367807743 : ℤ) = 3521133650062017 := by
    calc
      primes (367807743 : ℤ) = primes (367545599 : ℤ) + 4902230090017 := delta_367807743
      _ = (3516231419972000 : ℤ) + 4902230090017 := congrArg (· + (4902230090017 : ℤ)) prefix_367545599
      _ = 3521133650062017 := rfl
  have prefix_368069887 : primes (368069887 : ℤ) = 3526008472965366 := by
    calc
      primes (368069887 : ℤ) = primes (367807743 : ℤ) + 4874822903349 := delta_368069887
      _ = (3521133650062017 : ℤ) + 4874822903349 := congrArg (· + (4874822903349 : ℤ)) prefix_367807743
      _ = 3526008472965366 := rfl
  have prefix_368332031 : primes (368332031 : ℤ) = 3530863565388456 := by
    calc
      primes (368332031 : ℤ) = primes (368069887 : ℤ) + 4855092423090 := delta_368332031
      _ = (3526008472965366 : ℤ) + 4855092423090 := congrArg (· + (4855092423090 : ℤ)) prefix_368069887
      _ = 3530863565388456 := rfl
  have prefix_368594175 : primes (368594175 : ℤ) = 3535759702880998 := by
    calc
      primes (368594175 : ℤ) = primes (368332031 : ℤ) + 4896137492542 := delta_368594175
      _ = (3530863565388456 : ℤ) + 4896137492542 := congrArg (· + (4896137492542 : ℤ)) prefix_368332031
      _ = 3535759702880998 := rfl
  have prefix_368856319 : primes (368856319 : ℤ) = 3540663010599516 := by
    calc
      primes (368856319 : ℤ) = primes (368594175 : ℤ) + 4903307718518 := delta_368856319
      _ = (3535759702880998 : ℤ) + 4903307718518 := congrArg (· + (4903307718518 : ℤ)) prefix_368594175
      _ = 3540663010599516 := rfl
  have prefix_369118463 : primes (369118463 : ℤ) = 3545549875641502 := by
    calc
      primes (369118463 : ℤ) = primes (368856319 : ℤ) + 4886865041986 := delta_369118463
      _ = (3540663010599516 : ℤ) + 4886865041986 := congrArg (· + (4886865041986 : ℤ)) prefix_368856319
      _ = 3545549875641502 := rfl
  have prefix_369380607 : primes (369380607 : ℤ) = 3550438739545298 := by
    calc
      primes (369380607 : ℤ) = primes (369118463 : ℤ) + 4888863903796 := delta_369380607
      _ = (3545549875641502 : ℤ) + 4888863903796 := congrArg (· + (4888863903796 : ℤ)) prefix_369118463
      _ = 3550438739545298 := rfl
  have prefix_369642751 : primes (369642751 : ℤ) = 3555331436757643 := by
    calc
      primes (369642751 : ℤ) = primes (369380607 : ℤ) + 4892697212345 := delta_369642751
      _ = (3550438739545298 : ℤ) + 4892697212345 := congrArg (· + (4892697212345 : ℤ)) prefix_369380607
      _ = 3555331436757643 := rfl
  have prefix_369904895 : primes (369904895 : ℤ) = 3560279758431569 := by
    calc
      primes (369904895 : ℤ) = primes (369642751 : ℤ) + 4948321673926 := delta_369904895
      _ = (3555331436757643 : ℤ) + 4948321673926 := congrArg (· + (4948321673926 : ℤ)) prefix_369642751
      _ = 3560279758431569 := rfl
  have prefix_370167039 : primes (370167039 : ℤ) = 3565183846442426 := by
    calc
      primes (370167039 : ℤ) = primes (369904895 : ℤ) + 4904088010857 := delta_370167039
      _ = (3560279758431569 : ℤ) + 4904088010857 := congrArg (· + (4904088010857 : ℤ)) prefix_369904895
      _ = 3565183846442426 := rfl
  have prefix_370429183 : primes (370429183 : ℤ) = 3570076218155980 := by
    calc
      primes (370429183 : ℤ) = primes (370167039 : ℤ) + 4892371713554 := delta_370429183
      _ = (3565183846442426 : ℤ) + 4892371713554 := congrArg (· + (4892371713554 : ℤ)) prefix_370167039
      _ = 3570076218155980 := rfl
  have prefix_370691327 : primes (370691327 : ℤ) = 3574991326404726 := by
    calc
      primes (370691327 : ℤ) = primes (370429183 : ℤ) + 4915108248746 := delta_370691327
      _ = (3570076218155980 : ℤ) + 4915108248746 := congrArg (· + (4915108248746 : ℤ)) prefix_370429183
      _ = 3574991326404726 := rfl
  have prefix_370953471 : primes (370953471 : ℤ) = 3579876171678541 := by
    calc
      primes (370953471 : ℤ) = primes (370691327 : ℤ) + 4884845273815 := delta_370953471
      _ = (3574991326404726 : ℤ) + 4884845273815 := congrArg (· + (4884845273815 : ℤ)) prefix_370691327
      _ = 3579876171678541 := rfl
  have prefix_371215615 : primes (371215615 : ℤ) = 3584824953532535 := by
    calc
      primes (371215615 : ℤ) = primes (370953471 : ℤ) + 4948781853994 := delta_371215615
      _ = (3579876171678541 : ℤ) + 4948781853994 := congrArg (· + (4948781853994 : ℤ)) prefix_370953471
      _ = 3584824953532535 := rfl
  exact prefix_371215615

#print axioms endpoint

end OMA.S_mo_212985.BitSieve.Certified.Legendre244ThirdPart006
