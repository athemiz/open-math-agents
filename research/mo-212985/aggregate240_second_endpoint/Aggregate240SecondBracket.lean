import Aggregate240SecondEndpoint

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
    (compositeMask 245648639 AggregateRows.rows).testBit 0 = false := by
  kernel_rfl

theorem aggregate_second_terminal_prime : (245648639 : ℕ).Prime :=
  (prime_iff_unmarked (first := 245648639) (i := 0) AggregateRows.rows_ok
    (by decide) (by decide) (by decide) (by decide)).mp terminal_bit

private theorem second_terminal_step :
    primes (245648639 : ℤ) = primes (245648638 : ℤ) + 245648639 := by
  apply aggregate_mask (base := 245648638) (width := 1) (depth := 0) (composite := 0)
    (by decide) _ (by kernel_rfl)
  intro i hi
  have hz : i = 0 := by omega
  subst i
  simpa using aggregate_second_terminal_prime

theorem aggregate_second_previous : primes (245648638 : ℤ) = 1604393249513685 := by
  linarith only [second_terminal_step, aggregate_second_endpoint]

theorem aggregate_second_bracket :
    primes (245648638 : ℤ) = 1604393249513685 ∧
    primes (245648639 : ℤ) = 1604393495162324 :=
  ⟨aggregate_second_previous, aggregate_second_endpoint⟩

#print axioms aggregate_second_terminal_prime
#print axioms aggregate_second_previous
#print axioms aggregate_second_bracket
#print axioms AggregateRows.rows_ok
#print axioms aggregate_segment
#print axioms aggregate_first_endpoint

end OMA.S_mo_212985.BitSieve.Certified
