import legendre244_correct
import legendre244_eval
import PotenciasPrimasNaJanela

namespace OMA.S_mo_212985.LegendreSieve.Executable

theorem progress_primes (n : ℕ) : Progress.primes (n : ℤ) = (primeSum n : ℤ) := by
  rw [TerminalPrimePower.primes_eq_sum_primesLE, primeSum_correct]
  simp

theorem prefix_1000 : Progress.primes (1000 : ℤ) = 76127 := by
  rw [show (1000 : ℤ) = ((1000 : ℕ) : ℤ) by rfl, progress_primes, legendre244_1000]
  rfl

theorem prefix_10000 : Progress.primes (10000 : ℤ) = 5736396 := by
  rw [show (10000 : ℤ) = ((10000 : ℕ) : ℤ) by rfl, progress_primes, legendre244_10000]
  rfl

theorem prefix_100000 : Progress.primes (100000 : ℤ) = 454396537 := by
  rw [show (100000 : ℤ) = ((100000 : ℕ) : ℤ) by rfl, progress_primes, legendre244_100000]
  rfl

theorem prefix_1000000 : Progress.primes (1000000 : ℤ) = 37550402023 := by
  rw [show (1000000 : ℤ) = ((1000000 : ℕ) : ℤ) by rfl, progress_primes, legendre244_1000000]
  rfl

#print axioms progress_primes
#print axioms prefix_1000
#print axioms prefix_10000
#print axioms prefix_100000
#print axioms prefix_1000000

end OMA.S_mo_212985.LegendreSieve.Executable
