import FastFourthRead

namespace OMA.S_mo_212985.FourthRough

theorem oracle_correct (x : ℕ) : oracle x = RoughRecursion.primePrefix x := by
  unfold oracle
  split
  next small => exact FastPages.read_correct small
  next large => rfl

#print axioms oracle_correct

end OMA.S_mo_212985.FourthRough
