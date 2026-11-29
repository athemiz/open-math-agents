import Aggregate234FirstEndpoint

namespace OMA.S_mo_212985.BitSieve.Certified

open Progress Lean Elab Tactic

set_option maxRecDepth 160000
set_option maxHeartbeats 0

local elab "kernel_rfl" : tactic => do
  let goal ← getMainGoal
  match ← goal.getType with
  | .app (.app (.app (.const ``Eq us) α) _) rhs =>
    goal.assign (mkApp2 (mkConst ``Eq.refl us) α rhs)
    replaceMainGoal []
  | _ => throwError "expected an equality"

private theorem terminal_bit :
    (compositeMask 173297087 AggregateRows.rows).testBit 0 = false := by
  kernel_rfl

theorem aggregate_first_terminal_prime : (173297087 : ℕ).Prime :=
  (prime_iff_unmarked (first := 173297087) (i := 0) AggregateRows.rows_ok
    (by decide) (by decide) (by decide) (by decide)).mp terminal_bit

private theorem first_terminal_step :
    primes (173297087 : ℤ) = primes (173297086 : ℤ) + 173297087 := by
  apply aggregate_mask (base := 173297086) (width := 1) (depth := 0) (composite := 0)
    (by decide) _ (by kernel_rfl)
  intro i hi
  have hz : i = 0 := by omega
  subst i
  simpa using aggregate_first_terminal_prime

theorem aggregate_first_previous : primes (173297086 : ℤ) = 813577554245256 := by
  calc
    primes (173297086 : ℤ) = primes (173297086 : ℤ) + 173297087 - 173297087 := by
      simp only [add_sub_cancel_right]
    _ = primes (173297087 : ℤ) - 173297087 :=
      congrArg (· - (173297087 : ℤ)) first_terminal_step.symm
    _ = 813577727542343 - 173297087 :=
      congrArg (· - (173297087 : ℤ)) aggregate_first_endpoint
    _ = 813577554245256 := rfl

theorem aggregate_first_bracket :
    primes (173297086 : ℤ) = 813577554245256 ∧
    primes (173297087 : ℤ) = 813577727542343 :=
  ⟨aggregate_first_previous, aggregate_first_endpoint⟩

#print axioms aggregate_first_terminal_prime
#print axioms aggregate_first_bracket
#print axioms AggregateRows.rows_ok
#print axioms aggregate_segment
#print axioms SixtySevenMillion.checked_endpoint

end OMA.S_mo_212985.BitSieve.Certified
