import LocalPrimeScans
import FifthUpper
import SixthUpper

namespace OMA.S_mo_212985.LocalPrimeMasses

open Progress

theorem fifth_no_triangular_prime_prefixes :
    (integerSums ∩ primeSums) ∩ Set.Icc (83545515851537394 : ℤ) (83568312236849895 : ℤ) = ∅ := by
  apply fifth_window_of_start
  have center := LowerFactors.Range.AfterFifth.fifth_prime_sum
  have increment := fifth_left_exact
  omega

#print axioms fifth_no_triangular_prime_prefixes

theorem sixth_no_triangular_prime_prefixes :
    (integerSums ∩ primeSums) ∩ Set.Icc (208937171148333247 : ℤ) (208973311448463661 : ℤ) = ∅ := by
  apply sixth_window_of_start
  have center := LowerFactors.Range.AfterSixth.sixth_prime_sum
  have increment := sixth_left_exact
  omega

#print axioms sixth_no_triangular_prime_prefixes

end OMA.S_mo_212985.LocalPrimeMasses
