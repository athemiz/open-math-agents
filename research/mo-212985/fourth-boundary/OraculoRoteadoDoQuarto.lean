import PaginasRoteadasDoQuarto
import ListasDoQuarto
import Mathlib.Tactic.IntervalCases

namespace OMA.S_mo_212985.FourthRouted

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem page_eq {j : ℕ} (hj : j < 288) : page j = FourthRough.page j := by
  interval_cases j <;> rough_kernel_refl

def oracle (x : ℕ) := if x < 36864 then read x else RoughRecursion.primePrefix x

theorem oracle_eq : oracle = FourthRough.oracle := by
  funext x
  unfold oracle FourthRough.oracle
  split
  next hx =>
    unfold read FourthRough.read
    rw [page_eq (by omega)]
  next hx => rfl

#print axioms oracle_eq

end OMA.S_mo_212985.FourthRouted
