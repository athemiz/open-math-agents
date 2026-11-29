import SaltoPrimoDoQuarto

namespace OMA.S_mo_212985

open Progress LowerFactors.Range

example : primes (1343338848 : ℤ) = 44000969985220857 ∧
    primes (1343338849 : ℤ) = 44000971328559706 :=
  AfterFourth.bracket_of_endpoint FourthBoundary.fourth_prime_sum

example : total (296651209 : ℤ) = 44000970048906445 := AfterFourth.fourth_triangle

example : (44000970048906445 : ℤ) ∉ primeSums := FourthBoundary.fourth_skipped

#print axioms FourthBoundary.fourth_prime_sum
#print axioms FourthBoundary.fourth_skipped

end OMA.S_mo_212985
