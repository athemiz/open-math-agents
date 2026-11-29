import ContinuarDepoisDoEncontro
import PotenciasPrimasNaJanela
import FifthPrimality

namespace OMA.S_mo_212985.LowerFactors.Range.AfterFifth

open Progress

set_option maxRecDepth 160000
set_option maxHeartbeats 0

theorem terminal_prime : (1865955979 : ℕ).Prime := by
  exact FifthPrimality.terminal_prime

theorem terminal_step : primes (1865955979 : ℤ) = primes (1865955978 : ℤ) + 1865955979 := by
  change primes ((((1865955978 : ℕ) + 1 : ℕ)) : ℤ) = primes (((1865955978 : ℕ)) : ℤ) + 1865955979
  rw [TerminalPrimePower.primes_eq_sum_primesLE, TerminalPrimePower.primes_eq_sum_primesLE,
    Nat.primesLE_succ, if_pos terminal_prime, Finset.sum_insert (Nat.notMem_primesLE _), add_comm]
  rfl

theorem bracket_of_endpoint (sum : primes (1865955979 : ℤ) = 83556903381372525) :
    primes (1865955978 : ℤ) = 83556901515416546 ∧ primes (1865955979 : ℤ) = 83556903381372525 :=
  ⟨by linarith only [terminal_step, sum], sum⟩

theorem fifth_triangle : total (408795555 : ℤ) = 83556903098276790 := by
  have double := twice_total 408795555
  norm_num at double
  omega

theorem skipped_of_endpoint (sum : primes (1865955979 : ℤ) = 83556903381372525) :
    (83556903098276790 : ℤ) ∉ primeSums := by
  obtain ⟨below, above⟩ := bracket_of_endpoint sum
  apply AfterFirst.strict_prime_gap (n := 1865955978)
  · rw [below]; decide
  · change (83556903098276790 : ℤ) < primes 1865955979
    rw [above]; decide

#print axioms terminal_prime
#print axioms bracket_of_endpoint
#print axioms skipped_of_endpoint

end OMA.S_mo_212985.LowerFactors.Range.AfterFifth
