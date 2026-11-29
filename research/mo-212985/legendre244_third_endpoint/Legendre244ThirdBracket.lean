import Legendre244ThirdEndpoint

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
    (compositeMask 372208231 Legendre244Rows.rows).testBit 0 = false := by
  kernel_rfl

theorem aggregate_third_terminal_prime : (372208231 : ℕ).Prime :=
  (prime_iff_unmarked (first := 372208231) (i := 0) Legendre244Rows.rows_ok
    (by decide) (by decide) (by decide) (by decide)).mp terminal_bit

private theorem third_terminal_step :
    primes (372208231 : ℤ) = primes (372208230 : ℤ) + 372208231 := by
  apply aggregate_mask (base := 372208230) (width := 1) (depth := 0) (composite := 0)
    (by decide) _ (by kernel_rfl)
  intro i hi
  have hz : i = 0 := by omega
  subst i
  simpa using aggregate_third_terminal_prime

theorem aggregate_third_previous : primes (372208230 : ℤ) = 3603538803839620 := by
  linarith only [third_terminal_step, aggregate_third_endpoint]

theorem aggregate_third_bracket :
    primes (372208230 : ℤ) = 3603538803839620 ∧
    primes (372208231 : ℤ) = 3603539176047851 :=
  ⟨aggregate_third_previous, aggregate_third_endpoint⟩

#print axioms aggregate_third_terminal_prime
#print axioms aggregate_third_previous
#print axioms aggregate_third_bracket
#print axioms Legendre244Rows.rows_ok
#print axioms aggregate_segment
#print axioms aggregate_second_endpoint

end OMA.S_mo_212985.BitSieve.Certified
