import LocalPrimeWindows

namespace OMA.S_mo_212985.LocalPrimeMasses

open Progress

example :
    (integerSums ∩ primeSums) ∩ Set.Icc (83545515851537394 : ℤ) 83568312236849895 = ∅ :=
  fifth_no_triangular_prime_prefixes

example :
    (integerSums ∩ primeSums) ∩ Set.Icc (208937171148333247 : ℤ) 208973311448463661 = ∅ :=
  sixth_no_triangular_prime_prefixes

#print axioms fifth_left_exact
#print axioms fifth_right_exact
#print axioms sixth_left_exact
#print axioms sixth_right_exact
#print axioms fifth_window_of_start
#print axioms sixth_window_of_start
#print axioms fifth_no_triangular_prime_prefixes
#print axioms sixth_no_triangular_prime_prefixes

end OMA.S_mo_212985.LocalPrimeMasses
