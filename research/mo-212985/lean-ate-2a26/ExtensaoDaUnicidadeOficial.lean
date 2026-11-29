import CertificadoCemTrilhoes
import QuadradosPorRestos

namespace OMA.S_mo_212985.BitSieve.Certified.SixtySevenMillion

open Progress TerminalPrimePower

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

/-- A checked continuation rules out each new common value. The earlier
theorem is used through its public closed-range interface. -/
theorem closed_range_of_extension {last s : ℕ} (certificate : Checked allowed last s)
    (x : ℤ) (mem : x ∈ integerSums ∩ nonprimeSums ∩ primeSums) (upper : x ≤ (s : ℤ)) :
    x = 28 := by
  by_cases small : x ≤ 103572246995362
  · exact HundredTrillion.closed_range x mem small
  obtain ⟨⟨⟨t, triangular⟩, _⟩, ⟨p, prime, prime_value⟩⟩ := mem
  change total t = x at triangular
  change x = primes p at prime_value
  have p_nonneg : 0 ≤ p := by
    have := prime.two_le
    omega
  have t_nonneg : 0 ≤ t := by
    by_contra! negative
    have zero : total t = 0 :=
      by simp [total, Finset.Icc_eq_empty_of_lt (show t < 1 by omega)]
    omega
  have p_sum : primes (p.toNat : ℤ) = x := by
    simpa only [Int.toNat_of_nonneg p_nonneg] using prime_value.symm
  have t_sum : total (t.toNat : ℤ) = x := by
    simpa only [Int.toNat_of_nonneg t_nonneg] using triangular
  have within : p.toNat ≤ last := by
    by_contra! beyond
    have strict := strict_at_prime prime beyond
    rw [p_sum, ← certificate.1] at strict
    omega
  have test : allowed x.toNat = true := by
    simpa only [p_sum] using certificate.2 p.toNat within
  have square : (2*t.toNat+1)^2 = x.toNat*8+1 := by
    have sqZ : (2*(t.toNat : ℤ)+1)^2 = (x.toNat : ℤ)*8+1 := by
      rw [Int.toNat_of_nonneg (by omega : 0 ≤ x)]
      nlinarith only [Progress.twice_total t.toNat, t_sum]
    exact_mod_cast sqZ
  have allowed_cases : x.toNat ≤ 37551402026 ∨ x.toNat = 54047322253 := by
    simpa only [allowed, decide_eq_true_eq, ← square, Nat.sqrt_eq', ne_self_iff_false, or_false]
      using test
  omega

theorem interval_of_extension {last s : ℕ} (certificate : Checked allowed last s)
    (positive : (28 : ℤ) ≤ (s : ℤ)) :
    (integerSums ∩ nonprimeSums ∩ primeSums) ∩ Set.Iic (s : ℤ) = {28} := by
  ext x
  constructor
  · rintro ⟨mem, upper⟩
    exact Set.mem_singleton_iff.mpr (closed_range_of_extension certificate x mem upper)
  · intro mem
    obtain rfl := Set.mem_singleton_iff.mp mem
    exact ⟨witness, positive⟩

theorem check_by_residues : allowedByResidues = allowed :=
  funext allowedByResidues_eq

#print axioms closed_range_of_extension
#print axioms interval_of_extension

end OMA.S_mo_212985.BitSieve.Certified.SixtySevenMillion
