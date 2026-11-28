import ParidadeDosExtremos
import ParidadeDasPotenciasPrimas
import ContagemDosParesCertificada

namespace OMA.S_mo_212985.TerminalPrimePower

open Progress TerminalParity

private theorem first_count_odd : ((35872267 : ℕ).primeCounting : ZMod 2) = 1 := by
  rw [prime_counting_zmod_two, pair_count_35872267_zmod_two, higherPrimePowerCount_parity_35872267]
  decide

private theorem second_count_odd : ((235357947067 : ℕ).primeCounting : ZMod 2) = 1 := by
  rw [prime_counting_zmod_two, pair_count_235357947067_zmod_two, higherPrimePowerCount_parity_235357947067]
  decide

/-- The only triangular sum of initial primes with a prime-power complement is 10 at p=5. -/
theorem triangular_prime_power_iff {p t : ℕ} (pp : p.Prime) :
    total (t : ℤ) = primes (p : ℤ) ∧ IsPrimePow (others (p : ℤ)).toNat ↔ p = 5 ∧ t = 4 := by
  constructor
  · rintro ⟨hit, power⟩
    have lower : 2 ≤ primes (p : ℤ) := by
      rw [primes_eq_sum_primesLE]
      calc (2 : ℤ) = ∑ n ∈ ({2} : Finset ℕ), (n : ℤ) := by simp
           _ ≤ _ := by
             apply Finset.sum_le_sum_of_subset_of_nonneg
             · simpa using Nat.mem_primesLE.mpr ⟨pp.two_le, Nat.prime_two⟩
             · intros; positivity
    have ht : 1 ≤ t := by
      by_contra! small
      have z : t = 0 := by omega
      subst t
      change total (0 : ℤ) = primes (p : ℤ) at hit
      rw [show total (0 : ℤ) = 0 by decide] at hit
      omega
    obtain ⟨r, k, hr, _, eq⟩ := (isPrimePow_nat_iff _).mp power
    have nonneg : 0 ≤ others (p : ℤ) := by
      apply Finset.sum_nonneg
      intro z hz
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hz).1).1
      omega
    have integerPower : others (p : ℤ) = (r : ℤ)^k := by
      calc others (p : ℤ) = ((others (p : ℤ)).toNat : ℤ) := (Int.toNat_of_nonneg nonneg).symm
           _ = ((r^k : ℕ) : ℤ) := congrArg (fun x : ℕ => (x : ℤ)) eq.symm
           _ = _ := by push_cast; rfl
    exact prime_power_classification_of_two_counts first_count_odd second_count_odd pp ht hit hr integerPower
  · rintro ⟨rfl, rfl⟩
    refine ⟨by decide, (isPrimePow_nat_iff _).mpr ⟨5, 1, by decide, by decide, by decide⟩⟩

/-- No common value of all three prefixes has a prime-power complement at its prime endpoint. -/
theorem triple_excludes_prime_power {p t b : ℕ} (pp : p.Prime)
    (hitP : total (t : ℤ) = primes (p : ℤ)) (hitC : total (t : ℤ) = others (b : ℤ)) :
    ¬IsPrimePow (others (p : ℤ)).toNat := by
  intro power
  obtain ⟨rfl, rfl⟩ := (triangular_prime_power_iff pp).mp ⟨hitP, power⟩
  have monotone : Monotone others := by
    intro a c hac
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hac)
    · intro z hz _
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hz).1).1
      omega
  change total (4 : ℤ) = others (b : ℤ) at hitC
  rw [show total (4 : ℤ) = 10 by decide] at hitC
  by_cases small : b ≤ 5
  · have le := monotone (show (b : ℤ) ≤ 5 by exact_mod_cast small)
    change others (b : ℤ) ≤ others (5 : ℤ) at le
    rw [show others (5 : ℤ) = 5 by decide] at le
    omega
  · have le := monotone (show (6 : ℤ) ≤ b by omega)
    change others (6 : ℤ) ≤ others (b : ℤ) at le
    rw [show others (6 : ℤ) = 11 by decide] at le
    omega

end OMA.S_mo_212985.TerminalPrimePower

#print axioms OMA.S_mo_212985.TerminalPrimePower.triangular_prime_power_iff
#print axioms OMA.S_mo_212985.TerminalPrimePower.triple_excludes_prime_power
