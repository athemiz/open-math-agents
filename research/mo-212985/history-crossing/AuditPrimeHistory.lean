import PrimeHistoryReduction

open OMA.S_mo_212985 OMA.S_mo_212985.PrimeHistory

example : integerSums ∩ nonprimeSums ∩ primeSums = {28} ↔ excludesMatchingHistory :=
  original_iff_excludesMatchingHistory

#print axioms sameHistory_in_prime_jump
#print axioms mem_iff_two_predecessors
#print axioms original_iff_excludesMatchingHistory
