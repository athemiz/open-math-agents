import FourthMeissel
import FourthPrimeGap

namespace OMA.S_mo_212985.LowerFactors.Range.FourthBoundary

open Progress

theorem prime_value_of_meissel
    (sifted : LegendreSieve.S 1343338849 1104 = 72398750852640833)
    (pairs : FourthMeissel.semiprimeSum 1343338849 1103 = 28397779524081127) :
    primes (1343338849 : ℤ) = 44000971328559706 := by
  have partitionAt := FourthMeissel.meissel (v := 1343338849) (r := 1103) (by decide)
  rw [sifted, pairs] at partitionAt
  have exactSum : FourthMeissel.primePrefix 1343338849 = 44000971328559706 := by omega
  exact (FourthMeissel.cast_primePrefix 1343338849).symm.trans (by exact_mod_cast exactSum)

#print axioms prime_value_of_meissel

end OMA.S_mo_212985.LowerFactors.Range.FourthBoundary
