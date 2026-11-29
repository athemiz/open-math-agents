import SomaDaMascaraPrima
import Legendre244ThirdRows

namespace OMA.S_mo_212985.BitSieve.Certified.Legendre244ThirdPart007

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

private theorem delta_371477759 : primes (371477759 : ℤ) = primes (371215615 : ℤ) + 4938911684724 :=
  aggregate_segment (a := 371215615) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (371215615+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (371215615+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_371739903 : primes (371739903 : ℤ) = primes (371477759 : ℤ) + 4896686421579 :=
  aggregate_segment (a := 371477759) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (371477759+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (371477759+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_372002047 : primes (372002047 : ℤ) = primes (371739903 : ℤ) + 4988635129205 :=
  aggregate_segment (a := 371739903) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (371739903+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (371739903+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_372208231 : primes (372208231 : ℤ) = primes (372002047 : ℤ) + 3889989279808 :=
  aggregate_segment (a := 372002047) (offset := 0) (k := 206184) (depth := 18)
    (macroMask := lowBits (compositeMask (372002047+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (372002047+1) rows) 262144) 206184)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

theorem endpoint (anchor : primes (371215615 : ℤ) = 3584824953532535) : primes (372208231 : ℤ) = 3603539176047851 := by
  have prefix_371477759 : primes (371477759 : ℤ) = 3589763865217259 := by
    calc
      primes (371477759 : ℤ) = primes (371215615 : ℤ) + 4938911684724 := delta_371477759
      _ = (3584824953532535 : ℤ) + 4938911684724 := congrArg (· + (4938911684724 : ℤ)) anchor
      _ = 3589763865217259 := rfl
  have prefix_371739903 : primes (371739903 : ℤ) = 3594660551638838 := by
    calc
      primes (371739903 : ℤ) = primes (371477759 : ℤ) + 4896686421579 := delta_371739903
      _ = (3589763865217259 : ℤ) + 4896686421579 := congrArg (· + (4896686421579 : ℤ)) prefix_371477759
      _ = 3594660551638838 := rfl
  have prefix_372002047 : primes (372002047 : ℤ) = 3599649186768043 := by
    calc
      primes (372002047 : ℤ) = primes (371739903 : ℤ) + 4988635129205 := delta_372002047
      _ = (3594660551638838 : ℤ) + 4988635129205 := congrArg (· + (4988635129205 : ℤ)) prefix_371739903
      _ = 3599649186768043 := rfl
  have prefix_372208231 : primes (372208231 : ℤ) = 3603539176047851 := by
    calc
      primes (372208231 : ℤ) = primes (372002047 : ℤ) + 3889989279808 := delta_372208231
      _ = (3599649186768043 : ℤ) + 3889989279808 := congrArg (· + (3889989279808 : ℤ)) prefix_372002047
      _ = 3603539176047851 := rfl
  exact prefix_372208231

#print axioms endpoint

end OMA.S_mo_212985.BitSieve.Certified.Legendre244ThirdPart007
