import FourthSmallBand001
import FourthSmallBand002
import FourthSmallBand003
import FourthSmallBand004
import FourthSmallBand005
import legendre244_anchors
import FourthMeissel

namespace OMA.S_mo_212985.FourthSmallPrefix

open Progress FourthMeissel BitSieve BitSieve.Certified.FourthCubeRows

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

private theorem base : primes (1103 : ℤ) = 94056 := by
  have sum : LegendreSieve.Executable.primeSum 1103 = 94056 := by kernel_rfl
  have original := LegendreSieve.Executable.progress_primes 1103
  rw [sum] at original
  exact original

def read (x : ℕ) : ℕ :=
  if x ≤ 263247 then FourthSmallBand001.read x else
  if x ≤ 525391 then FourthSmallBand002.read x else
  if x ≤ 787535 then FourthSmallBand003.read x else
  if x ≤ 1049679 then FourthSmallBand004.read x else
  FourthSmallBand005.read x

theorem read_correct {x : ℕ} (lo : 1103 ≤ x) (hi : x ≤ 1216847) : read x = primePrefix x := by
  have exact_value : primes (x : ℤ) = (read x : ℤ) := by
    have p1 := FourthSmallBand001.endpoint base
    have p2 := FourthSmallBand002.endpoint p1
    have p3 := FourthSmallBand003.endpoint p2
    have p4 := FourthSmallBand004.endpoint p3
    unfold read
    split
    · exact FourthSmallBand001.correct base (by omega) (by omega)
    · skip
      split
      · exact FourthSmallBand002.correct p1 (by omega) (by omega)
      · skip
        split
        · exact FourthSmallBand003.correct p2 (by omega) (by omega)
        · skip
          split
          · exact FourthSmallBand004.correct p3 (by omega) (by omega)
          · skip
            exact FourthSmallBand005.correct p4 (by omega) (by omega)
  exact_mod_cast exact_value.symm.trans (cast_primePrefix x).symm

#print axioms read_correct

end OMA.S_mo_212985.FourthSmallPrefix
