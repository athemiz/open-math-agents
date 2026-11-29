import CrivoExecutavelDosQuocientes
import Lean.Elab.Tactic.Basic
open OMA.S_mo_212985.LegendreSieve.Executable Lean Elab Tactic

set_option maxRecDepth 500000
set_option maxHeartbeats 0

local elab "kernel_rfl" : tactic => do
  let goal ← getMainGoal
  match ← goal.getType with
  | .app (.app (.app (.const ``Eq us) α) _) rhs =>
    goal.assign (mkApp2 (mkConst ``Eq.refl us) α rhs)
    replaceMainGoal []
  | _ => throwError "expected an equality"

run_cmd do IO.println s!"start {← IO.monoMsNow}"
theorem legendre244_1000 : primeSum 1000 = 76127 := by kernel_rfl
run_cmd do IO.println s!"1000 {← IO.monoMsNow}"
theorem legendre244_10000 : primeSum 10000 = 5736396 := by kernel_rfl
run_cmd do IO.println s!"10000 {← IO.monoMsNow}"
theorem legendre244_100000 : primeSum 100000 = 454396537 := by kernel_rfl
run_cmd do IO.println s!"100000 {← IO.monoMsNow}"
theorem legendre244_1000000 : primeSum 1000000 = 37550402023 := by kernel_rfl
run_cmd do IO.println s!"1000000 {← IO.monoMsNow}"

#print axioms legendre244_1000
#print axioms legendre244_10000
#print axioms legendre244_100000
#print axioms legendre244_1000000
