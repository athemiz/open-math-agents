import FifthSifted
import FifthSemiprimes
import FifthPrimeGap

namespace OMA.S_mo_212985.LowerFactors.Range.AfterFifth

open Progress

theorem fifth_prime_sum : primes (1865955979 : ℤ) = 83556903381372525 := by
  have part := FourthMeissel.meissel (v := 1865955979) (r := 1231) (by decide)
  rw [FifthRough.sifted, FifthSemiprime.corrected] at part
  have eq : FourthMeissel.primePrefix 1865955979 = 83556903381372525 := by omega
  exact (FourthMeissel.cast_primePrefix 1865955979).symm.trans (by exact_mod_cast eq)

theorem fifth_bracket :
    primes (1865955978 : ℤ) = 83556901515416546 ∧ primes (1865955979 : ℤ) = 83556903381372525 := bracket_of_endpoint fifth_prime_sum

theorem fifth_skipped : (83556903098276790 : ℤ) ∉ primeSums := skipped_of_endpoint fifth_prime_sum

#print axioms fifth_prime_sum
#print axioms fifth_bracket
#print axioms fifth_skipped

end OMA.S_mo_212985.LowerFactors.Range.AfterFifth
