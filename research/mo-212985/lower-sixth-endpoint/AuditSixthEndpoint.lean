import SixthEndpoint

namespace OMA.S_mo_212985.LowerSixthEndpoint

open Progress

example : others (663430730 : ℤ) = total (646460121 : ℤ) := lower_eq

example :
    (208955344344897381 : ℤ) ∈ integerSums ∩ nonprimeSums ∧
    (208955344344897381 : ℤ) ∉ primeSums := sixth_endpoint

#print axioms prime_sum
#print axioms not_prime
#print axioms lower_eq
#print axioms sixth_endpoint

end OMA.S_mo_212985.LowerSixthEndpoint
