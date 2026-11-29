import HistoryPrimeGrowth

open scoped BigOperators

example (n : ℕ) (hn : 400000000 ≤ n) :
    32 * n ^ 3 ≤ (8 * ((∑ q ∈ Nat.primesLE n, q) - 3 * n) + 1) ^ 2 :=
  HistoryPrimeGrowth.primeMass_sub_three_mul_sq n hn

#print axioms HistoryPrimeGrowth.primeMass_sub_three_mul_sq
