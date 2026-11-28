import RamosFinitosDaPotenciaPrima
import CotaDiadicaDosPrimos
import PesosDeSelberg

namespace OMA.S_mo_212985.TerminalPrimePower

open Progress

/-- The only two unchecked large endpoints in the prime-power classification. -/
theorem terminal_prime_power_two_endpoints {p t r k : ℕ} (pp : p.Prime)
    (large : 2^23 < p) (ht : 1 ≤ t) (hit : total (t : ℤ) = primes (p : ℤ))
    (hr : r.Prime) (power : others (p : ℤ) = (r : ℤ)^k) :
    r = 3 ∧ p = 5*t+2 ∧ (p = 35872267 ∨ p = 235357947067) := by
  have lower : 1000 ≤ p := by omega
  have narrow : r = 3 ∧ p = 5*t+2 := by
    rcases terminal_prime_power_index_trichotomy lower hit hr power with pair | eq | ⟨_, eq⟩
    · exact pair
    · have bound := TerminalBound.prime_sum_bound_two_pow_23 p large.le
      have eqZ : (p : ℤ) = 3*(t : ℤ)+1 := by exact_mod_cast eq
      rw [← hit, eqZ] at bound
      have htZ : (1 : ℤ) ≤ t := by exact_mod_cast ht
      exfalso
      nlinarith only [bound, twice_total t, htZ]
    · exact (no_terminal_ratio_five_halves pp lower hit hr power eq).elim
  have cap : p < 2^72 := by
    by_contra! high
    have bound := prime_sum_bound_seventy_two high
    have eqZ : (p : ℤ) = 5*(t : ℤ)+2 := by exact_mod_cast narrow.2
    rw [← hit, eqZ] at bound
    have htZ : (1 : ℤ) ≤ t := by exact_mod_cast ht
    nlinarith only [bound, twice_total t, htZ]
  have endpts := (terminal_ratio_three_halves_survivors pp large (by omega) hit hr power narrow.2).2
  exact ⟨narrow.1, narrow.2, by omega⟩

end OMA.S_mo_212985.TerminalPrimePower

#print axioms OMA.S_mo_212985.TerminalPrimePower.terminal_prime_power_two_endpoints
