import CertificadoAteDois26

namespace OMA.S_mo_212985.BitSieve.Certified.SixtySevenMillion

example : (128615914639624 : ℤ) = Progress.primes (67108864 : ℕ) :=
  checked_endpoint.1

example : (integerSums ∩ nonprimeSums ∩ primeSums) ∩ Set.Iic (128615914639624 : ℤ) = {28} :=
  certified_interval

#print axioms certified_interval

end OMA.S_mo_212985.BitSieve.Certified.SixtySevenMillion
