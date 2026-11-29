import SixthSifted
import SixthSemiprimes
import SixthPrimality
import ContinuarDepoisDoEncontro
import PotenciasPrimasNaJanela

set_option maxRecDepth 160000
set_option maxHeartbeats 0

namespace OMA.S_mo_212985.LowerFactors.Range.AfterSixth

open Progress


theorem terminal_prime : (2983842709 : ℕ).Prime := SixthPrimality.terminal_prime

theorem sixth_prime_sum : primes (2983842709 : ℤ) = 208955345334060646 := by
  have part := FourthMeissel.meissel (v := 2983842709) (r := 1439) (by decide)
  rw [SixthRough.sifted, SixthSemiprime.corrected] at part
  have eq : FourthMeissel.primePrefix 2983842709 = 208955345334060646 := by omega
  exact (FourthMeissel.cast_primePrefix 2983842709).symm.trans (by exact_mod_cast eq)

theorem terminal_step : primes (2983842709 : ℤ) = primes (2983842708 : ℤ) + 2983842709 := by
  change primes (((2983842708 : ℕ) + 1 : ℕ) : ℤ) = primes (((2983842708 : ℕ)) : ℤ) + 2983842709
  rw [TerminalPrimePower.primes_eq_sum_primesLE, TerminalPrimePower.primes_eq_sum_primesLE,
    Nat.primesLE_succ, if_pos terminal_prime, Finset.sum_insert (Nat.notMem_primesLE _), add_comm]
  rfl

theorem sixth_bracket : primes (2983842708 : ℤ) = 208955342350217937 ∧ primes (2983842709 : ℤ) = 208955345334060646 :=
  ⟨by linarith only [terminal_step, sixth_prime_sum], sixth_prime_sum⟩

theorem sixth_triangle : total (646460121 : ℤ) = 208955344344897381 := by
  have double := twice_total 646460121
  norm_num at double
  omega

theorem sixth_crossing : primes (2983842708 : ℤ) < total (646460121 : ℤ) ∧
    total (646460121 : ℤ) < primes (2983842709 : ℤ) := by
  rw [sixth_bracket.1, sixth_bracket.2, sixth_triangle]
  decide

theorem sixth_excess : primes (2983842709 : ℤ) - total (646460121 : ℤ) = 989163265 := by
  calc
    _ = (208955345334060646 : ℤ) - 208955344344897381 := congrArg₂ (· - ·) sixth_prime_sum sixth_triangle
    _ = 989163265 := by decide

theorem sixth_skipped : (208955344344897381 : ℤ) ∉ primeSums := by
  apply AfterFirst.strict_prime_gap (n := 2983842708)
  · rw [← sixth_triangle]; exact sixth_crossing.1
  · change (208955344344897381 : ℤ) < primes 2983842709
    rw [← sixth_triangle]; exact sixth_crossing.2

#print axioms terminal_prime
#print axioms sixth_prime_sum
#print axioms sixth_bracket
#print axioms sixth_crossing
#print axioms sixth_excess
#print axioms sixth_skipped

end OMA.S_mo_212985.LowerFactors.Range.AfterSixth
