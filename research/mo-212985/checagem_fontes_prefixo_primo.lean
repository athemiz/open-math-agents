import CertificadoCemTrilhoes
import PotenciasPrimasNaJanela

namespace OMA.S_mo_212985.PairAudit

open Progress BitSieve TerminalPrimePower TerminalBound

private theorem strict_at_prime {a p : ℕ} (prime : p.Prime) (before : a < p) :
    primes (a : ℤ) < primes (p : ℤ) := by
  rw [primes_eq_sum_primesLE, primes_eq_sum_primesLE]
  have subset : Nat.primesLE a ⊆ Nat.primesLE p := by
    intro n hn
    obtain ⟨below, np⟩ := Nat.mem_primesLE.mp hn
    exact Nat.mem_primesLE.mpr ⟨below.trans before.le, np⟩
  exact Finset.sum_lt_sum_of_subset subset (Nat.mem_primesLE.mpr ⟨le_rfl, prime⟩)
    (fun h => before.not_ge (Nat.le_of_mem_primesLE h)) (by exact_mod_cast prime.pos)
    (fun n _ _ => Int.natCast_nonneg n)

/-- A triangular prime prefix in the inclusive value range must be one of the five pairs. -/
theorem triangular_prime_prefixes_through_103572246995362 {p t : ℕ}
    (prime : p.Prime) (hit : total (t : ℤ) = primes (p : ℤ))
    (bound : primes (p : ℤ) ≤ 103572246995362) :
    (p = 5 ∧ t = 4) ∨ (p = 11 ∧ t = 7) ∨ (p = 1327 ∧ t = 516) ∨
      (p = 8539 ∧ t = 2904) ∨ (p = 1207429 ∧ t = 328777) := by
  let cert := Certified.HundredTrillion.checked_endpoint
  have endpoint : p ≤ 60030976 := by
    by_contra! later
    have strict := strict_at_prime prime later
    have bottom := cert.1
    omega
  by_cases small : p ≤ 2 ^ 23
  · exact triangular_prime_prefixes_to_two_pow23 prime small hit
  have after : 8388608 < p := by omega
  have strict := strict_at_prime prime after
  have earlier := Certified.Eight.checked_endpoint.1
  have above : 54047322253 < primes (p : ℤ) := by omega
  let s := (primes (p : ℤ)).toNat
  have value : (s : ℤ) = primes (p : ℤ) := Int.toNat_of_nonneg (by omega)
  have square : (2 * t + 1) ^ 2 = s * 8 + 1 := by
    exact_mod_cast (show (2 * (t : ℤ) + 1) ^ 2 = (s : ℤ) * 8 + 1 by
      nlinarith only [twice_total t, hit, value])
  have test : allowed s = true := cert.2 p endpoint
  have cases : s ≤ 37551402026 ∨ s = 54047322253 := by
    simpa only [allowed, decide_eq_true_eq, ← square, Nat.sqrt_eq', ne_self_iff_false,
      or_false] using test
  omega

#print axioms triangular_prime_prefixes_through_103572246995362

open Lean Elab Term in
/-- Reuse the checked prefix sums at the three larger positive witnesses. -/
local elab "known_prefix " id:ident : term => do
  let env ← getEnv
  let decl := `OMA.S_mo_212985.TerminalPrimePower ++ id.getId
  let roots := [`PotenciasPrimasNaJanela, `outputs.PotenciasPrimasNaJanela,
    `work.PotenciasPrimasNaJanela]
  let some result := (roots.map (fun modName => mkPrivateNameCore modName decl)).find? env.contains
    | throwError "missing prefix certificate {decl}"
  return mkConst result

private theorem total_from_arithmetic {t s : ℕ} (h : t * (t+1) = 2*s) :
    total (t : ℤ) = s := by
  have hz : (t : ℤ) * ((t : ℤ)+1) = 2*(s : ℤ) := by exact_mod_cast h
  linarith only [twice_total t, hz]

set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
theorem triangular_prime_prefixes_iff {p t : ℕ} :
    (p.Prime ∧ total (t : ℤ) = primes (p : ℤ) ∧ primes (p : ℤ) ≤ 103572246995362) ↔
    (p = 5 ∧ t = 4) ∨ (p = 11 ∧ t = 7) ∨ (p = 1327 ∧ t = 516) ∨
      (p = 8539 ∧ t = 2904) ∨ (p = 1207429 ∧ t = 328777) := by
  constructor
  · rintro ⟨prime, hit, cap⟩
    exact triangular_prime_prefixes_through_103572246995362 prime hit cap
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨by decide, by decide, by decide⟩
    · exact ⟨by decide, by decide, by decide⟩
    · change Nat.Prime 1327 ∧ total 516 = primes 1327 ∧ primes 1327 ≤ _
      have value : primes (1327 : ℤ) = 133386 :=
        ((known_prefix checked1327 : Checked _ 1327 133386).1).symm
      exact ⟨by norm_num, (total_from_arithmetic (t := 516) (s := 133386) (by decide)).trans value.symm,
        by rw [value]; decide⟩
    · change Nat.Prime 8539 ∧ total 2904 = primes 8539 ∧ primes 8539 ≤ _
      have value : primes (8539 : ℤ) = 4218060 :=
        ((known_prefix checked8539 : Checked _ 8539 4218060).1).symm
      exact ⟨by norm_num, (total_from_arithmetic (t := 2904) (s := 4218060) (by decide)).trans value.symm,
        by rw [value]; decide⟩
    · change Nat.Prime 1207429 ∧ total 328777 = primes 1207429 ∧ primes 1207429 ≤ _
      have value : primes (1207429 : ℤ) = 54047322253 :=
        ((known_prefix checked1207429 : Checked _ 1207429 54047322253).1).symm
      exact ⟨by norm_num, (total_from_arithmetic (t := 328777) (s := 54047322253) (by decide)).trans value.symm,
        by rw [value]; decide⟩

#print axioms triangular_prime_prefixes_iff

end OMA.S_mo_212985.PairAudit
