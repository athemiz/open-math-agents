import FastFourthPage
import Lean.Elab.Tactic.Basic

open Lean Elab Tactic

elab "fourth_kernel_rfl" : tactic => do
  let goal ← getMainGoal
  match ← goal.getType with
  | .app (.app (.app (.const ``Eq universes) type) _) rhs =>
    goal.assign (mkApp2 (mkConst ``Eq.refl universes) type rhs)
    replaceMainGoal []
  | _ => throwError "expected an equality"
