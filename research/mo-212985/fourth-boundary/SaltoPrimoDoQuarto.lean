import SomaCrivadaDoQuarto
import FourthSemiprimeNumerics
import SaltoDoQuartoPorMeissel

namespace OMA.S_mo_212985.LowerFactors.Range.FourthBoundary

open Progress

theorem fourth_prime_sum :
    primes (1343338849 : ℤ) = 44000971328559706 :=
  prime_value_of_meissel FourthRough.sifted FourthMeissel.semiprimes_target

theorem fourth_skipped : (44000970048906445 : ℤ) ∉ primeSums :=
  AfterFourth.skipped_of_endpoint fourth_prime_sum

#print axioms fourth_prime_sum
#print axioms fourth_skipped

end OMA.S_mo_212985.LowerFactors.Range.FourthBoundary
