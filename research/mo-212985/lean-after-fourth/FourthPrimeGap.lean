import FourthFullRows
import ContinuarDepoisDoEncontro

namespace OMA.S_mo_212985.LowerFactors.Range.AfterFourth

open Progress BitSieve BitSieve.Certified.FourthFullRows Lean Elab Tactic

set_option maxRecDepth 160000
set_option maxHeartbeats 0

local elab "kernel_rfl" : tactic => do
  let goal ← getMainGoal
  match ← goal.getType with
  | .app (.app (.app (.const ``Eq us) α) _) rhs =>
    goal.assign (mkApp2 (mkConst ``Eq.refl us) α rhs)
    replaceMainGoal []
  | _ => throwError "expected equality"

private theorem terminal_bit : (compositeMask 1343338849 (rows 1)).testBit 0 = false := by kernel_rfl

theorem terminal_prime : (1343338849 : ℕ).Prime :=
  (prime_iff_unmarked (first := 1343338849) (i := 0) (rows_ok 1)
    (by decide) (by decide) (by decide) (by decide)).mp terminal_bit

theorem terminal_step : primes (1343338849 : ℤ) = primes (1343338848 : ℤ) + 1343338849 := by
  change primes ((((1343338848 : ℕ) + 1 : ℕ)) : ℤ) = primes (((1343338848 : ℕ)) : ℤ) + 1343338849
  rw [TerminalPrimePower.primes_eq_sum_primesLE, TerminalPrimePower.primes_eq_sum_primesLE,
    Nat.primesLE_succ, if_pos terminal_prime, Finset.sum_insert (Nat.notMem_primesLE _), add_comm]
  rfl

theorem bracket_of_endpoint (sum : primes (1343338849 : ℤ) = 44000971328559706) :
    primes (1343338848 : ℤ) = 44000969985220857 ∧ primes (1343338849 : ℤ) = 44000971328559706 :=
  ⟨by linarith only [terminal_step, sum], sum⟩

theorem fourth_triangle : total (296651209 : ℤ) = 44000970048906445 := by
  have double := twice_total 296651209
  norm_num at double
  omega

theorem skipped_of_endpoint (sum : primes (1343338849 : ℤ) = 44000971328559706) :
    (44000970048906445 : ℤ) ∉ primeSums := by
  obtain ⟨below, above⟩ := bracket_of_endpoint sum
  apply AfterFirst.strict_prime_gap (n := 1343338848)
  · rw [below]; decide
  · change (44000970048906445 : ℤ) < primes 1343338849
    rw [above]; decide

#print axioms terminal_prime
#print axioms bracket_of_endpoint
#print axioms fourth_triangle
#print axioms skipped_of_endpoint

end OMA.S_mo_212985.LowerFactors.Range.AfterFourth
