import Mathlib

namespace OMA.S_mo_212985.TerminalCandidate

/-- The prime divisibility tests at primes up to h, except for the modulus. -/
def survives (h modulus n : ℕ) : Prop :=
  ∀ q ∈ Finset.Icc 2 h, q.Prime → q ≠ modulus → ¬ q ∣ n

/-- Below h squared, removing one prime from the sieve only introduces terms
that vanish modulo that same prime. All genuine primes in the interval survive. -/
theorem omit_modulus {h b m modulus : ℕ} (threshold : 1 ≤ h ∧ h ≤ b)
    (cap : m ≤ h^2) :
    (by classical exact ∑ k ∈ Finset.Ioo b m, if survives h modulus k then k else 0)
        ≡ (∑ k ∈ Finset.Ioo b m, if k.Prime then k else 0) [MOD modulus] := by
  classical
  apply Nat.ModEq.sum
  intro k hk
  obtain ⟨lo, hi⟩ := Finset.mem_Ioo.mp hk
  by_cases prime : k.Prime
  · have kept : survives h modulus k := by
      intro q hq pq _ divides
      have eq := (Nat.prime_dvd_prime_iff_eq pq prime).mp divides
      have bound := (Finset.mem_Icc.mp hq).2
      omega
    simp [prime, kept, Nat.ModEq]
  · by_cases kept : survives h modulus k
    · have pf := Nat.minFac_prime (show k ≠ 1 by omega)
      have small := Nat.minFac_sq_le_self (show 0 < k by omega) prime
      have limit : k.minFac ≤ h := by
        by_contra! contrary
        have exceeds := Nat.pow_le_pow_left (show h+1 ≤ k.minFac by omega) 2
        nlinarith
      have eq : k.minFac = modulus := by
        by_contra ne
        exact kept _ (Finset.mem_Icc.mpr ⟨pf.two_le, limit⟩) pf ne (Nat.minFac_dvd k)
      have divides : modulus ∣ k := eq ▸ Nat.minFac_dvd k
      simpa [prime, kept] using Nat.modEq_zero_iff_dvd.mpr divides
    · simp [prime, kept, Nat.ModEq]

#print axioms omit_modulus

end OMA.S_mo_212985.TerminalCandidate
