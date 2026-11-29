import PrimeHistoryCriterion
import HistoryPrimeGrowth

namespace OMA.S_mo_212985.PrimeHistory

open FourthMeissel

theorem sameHistory_in_prime_jump {x y p r : ℕ} (big : 400000000 ≤ p)
    (pPrime : p.Prime) (rPrime : r.Prime) (rp : r < p)
    (gap : ∀ q : ℕ, r < q → q < p → ¬ q.Prime)
    (xlo : primePrefix r < x) (xhi : x ≤ primePrefix p)
    (ylo : primePrefix r < y) (yhi : y ≤ primePrefix p) :
    sameHistory x y p r ↔ x = y := by
  have previous := primePrefix_at_next pPrime rp gap
  exact sameHistory_iff rPrime.pos rp.le (by omega) (by omega) xhi yhi
    (HistoryPrimeGrowth.primeMass_sub_three_mul_sq p big)

theorem mem_iff_two_predecessors {y p r : ℕ} (big : 400000000 ≤ p)
    (pPrime : p.Prime) (rPrime : r.Prime) (rp : r < p)
    (gap : ∀ q : ℕ, r < q → q < p → ¬ q.Prime)
    (lower : primePrefix r < y) (upper : y ≤ primePrefix p) :
    (y : ℤ) ∈ primeSums ↔ matchesPredecessors y p r :=
  mem_iff_history_of_growth pPrime rPrime rp gap lower upper
    (HistoryPrimeGrowth.primeMass_sub_three_mul_sq p big)

/-- State the entire test, including its applicability interval, using earlier sums. -/
theorem mem_from_prior_sums {y p r : ℕ} (big : 400000000 ≤ p)
    (pPrime : p.Prime) (rPrime : r.Prime) (rp : r < p)
    (gap : ∀ q : ℕ, r < q → q < p → ¬ q.Prime)
    (lower : primePrefix r < y) (upper : y ≤ primePrefix r + p) :
    (y : ℤ) ∈ primeSums ↔ matchesPredecessors y p r :=
  mem_iff_two_predecessors big pPrime rPrime rp gap lower
    (upper.trans_eq (primePrefix_at_next pPrime rp gap).symm)

#print axioms sameHistory_in_prime_jump
#print axioms mem_iff_two_predecessors
#print axioms mem_from_prior_sums

end OMA.S_mo_212985.PrimeHistory
