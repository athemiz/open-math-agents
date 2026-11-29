import SingletonAtPrimeWindows

open OMA.S_mo_212985
open OMA.S_mo_212985.PrimePrefixWindows

example :
    (integerSums ∩ nonprimeSums ∩ primeSums) ∩ Set.Iic (83568312562891379 : ℤ) = {28} :=
  singleton_through_fifth_prime_window

example :
    (integerSums ∩ primeSums) ∩ Set.Icc (208937170806672037 : ℤ) 208973311797279654 = ∅ :=
  sixth_padded

#print axioms singleton_through_fifth_prime_window
#print axioms sixth_padded
