import BaseDaProva

namespace OMA.S_mo_212985.BitSieve

/-- Prefix sums below the verified base, the bracketed exception, and
values that fail the triangular square test may pass the window check. -/
def allowed (s : ℕ) : Bool :=
  decide (s ≤ 37551402026 ∨ s = 54047322253 ∨ (s * 8 + 1).sqrt ^ 2 ≠ s * 8 + 1)

private theorem prefix_mono (lo : ℤ) (pick : ℤ → Prop) [DecidablePred pick]
    (nonneg : 0 ≤ lo) :
    Monotone (fun n : ℤ => ∑ z ∈ (Finset.Icc lo n).filter pick, z) := by
  intro a b hab
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro z hz
    rcases Finset.mem_filter.mp hz with ⟨hinterval, hpick⟩
    rcases Finset.mem_Icc.mp hinterval with ⟨hlo, hhi⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlo, hhi.trans hab⟩, hpick⟩
  · intro z hz _
    exact nonneg.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hz).1).1

private theorem primes_mono : Monotone Progress.primes :=
  prefix_mono 2 (fun z => z.toNat.Prime) (by decide)

private theorem others_mono : Monotone Progress.others :=
  prefix_mono 1 (fun z => ¬ z.toNat.Prime) (by decide)

private theorem prime_prefix_343101 :
    Progress.primes (343101 : ℤ) = Progress.primes (343100 : ℤ) := by
  have hnonprime : ¬ (343101 : ℕ).Prime :=
    Nat.not_prime_mul (a := 3) (b := 114367) (by decide) (by decide)
  have hfilter : ((Finset.Icc (2 : ℤ) 343101).filter fun z => z.toNat.Prime) =
      ((Finset.Icc (2 : ℤ) 343100).filter fun z => z.toNat.Prime) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_Icc]
    by_cases hz : z = 343101
    · subst z
      simp only [show (343101 : ℤ).toNat = 343101 by decide, hnonprime, and_false]
    · have hle : z ≤ 343101 ↔ z ≤ 343100 := by omega
      rw [hle]
  unfold Progress.primes
  rw [hfilter]

private theorem exception_bracket
    (bracket : (4811907078 : ℤ) = Progress.primes (343100 : ℕ)) :
    Progress.others (343100 : ℤ) = 54047069472 ∧
      Progress.others (343101 : ℤ) = 54047412573 := by
  have htotal_lo := Progress.twice_total 343100
  have htotal_hi := Progress.twice_total 343101
  norm_num at htotal_lo htotal_hi
  have hpartition_lo := Progress.partition 343100
  have hpartition_hi := Progress.partition 343101
  rw [prime_prefix_343101] at hpartition_hi
  change (4811907078 : ℤ) = Progress.primes (343100 : ℤ) at bracket
  constructor <;> omega

private theorem exception_not_others
    (bracket : (4811907078 : ℤ) = Progress.primes (343100 : ℕ)) (b : ℤ) :
    Progress.others b ≠ 54047322253 := by
  obtain ⟨hlo, hhi⟩ := exception_bracket bracket
  intro heq
  by_cases hb : b ≤ 343100
  · have hmon := others_mono hb
    omega
  · have hmon := others_mono (show (343101 : ℤ) ≤ b by omega)
    omega

/-- Translate the prefix check to the closed window in the original intersection. -/
theorem uniqueness_of_prefixes (last s : ℕ)
    (lastSum : (s : ℤ) = Progress.primes last)
    (window : ∀ p : ℕ, p ≤ last → allowed (Progress.primes p).toNat = true)
    (bracket : (4811907078 : ℤ) = Progress.primes (343100 : ℕ))
    (x : ℤ) (mem : x ∈ integerSums ∩ nonprimeSums ∩ primeSums) (upper : x ≤ (s : ℤ)) :
    x = 28 := by
  by_cases hsmall : x ≤ 37551402026
  · exact Progress.certified_closed_range x mem hsmall
  obtain ⟨⟨⟨t, ht⟩, ⟨b, _, hb⟩⟩, ⟨p, hp, hP⟩⟩ := mem
  change Progress.total t = x at ht
  change x = Progress.others b at hb
  change x = Progress.primes p at hP
  have hp2 : 2 ≤ p.toNat := hp.two_le
  have hpnonneg : 0 ≤ p := by omega
  have hprime : Progress.primes (p.toNat : ℤ) = x := by
    simpa only [Int.toNat_of_nonneg hpnonneg] using hP.symm
  have hallowed : allowed x.toNat = true := by
    by_cases hwithin : p.toNat ≤ last
    · simpa only [hprime] using window p.toNat hwithin
    · have horder : (last : ℤ) ≤ (p.toNat : ℤ) := by omega
      have hmon := primes_mono horder
      have hend : Progress.primes (last : ℤ) = x := by omega
      simpa only [hend] using window last le_rfl
  have hxnonneg : 0 ≤ x := by omega
  have htnonneg : 0 ≤ t := by
    by_contra! hnegative
    have hzero : Progress.total t = 0 := by
      simp [Progress.total, Finset.Icc_eq_empty_of_lt (show t < 1 by omega)]
    omega
  have htNat : Progress.total (t.toNat : ℤ) = x := by
    simpa only [Int.toNat_of_nonneg htnonneg] using ht
  have hsquare : (2 * t.toNat + 1) ^ 2 = x.toNat * 8 + 1 := by
    have hsqZ : (2 * (t.toNat : ℤ) + 1) ^ 2 = (x.toNat : ℤ) * 8 + 1 := by
      rw [Int.toNat_of_nonneg hxnonneg]
      nlinarith only [Progress.twice_total t.toNat, htNat]
    exact_mod_cast hsqZ
  simp only [allowed, decide_eq_true_eq] at hallowed
  rcases hallowed with hcutoff | hexception | hnot_square
  · omega
  · have heq : x = 54047322253 := by omega
    exact (exception_not_others bracket b (hb.symm.trans heq)).elim
  · rw [← hsquare, Nat.sqrt_eq'] at hnot_square
    exact (hnot_square rfl).elim

end OMA.S_mo_212985.BitSieve
