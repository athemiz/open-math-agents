import BaseDaProva

namespace OMA.S_mo_212985.TerminalCandidate

open Progress

/-- The upper mass if the integer immediately following n were prime.
The value uses only the genuine primes up to n. -/
noncomputable def candidateMass (n : ℕ) : ℤ := primes n + (n : ℤ) + 1

theorem strict_candidate : StrictMono candidateMass := by
  intro a b hab
  have incl : primes a ≤ primes b := by
    unfold primes
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k hk
      rcases Finset.mem_filter.mp hk with ⟨interval, prime⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp interval).1, by have := (Finset.mem_Icc.mp interval).2; omega⟩, prime⟩
    · intro k hk _
      have lo := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
      omega
  unfold candidateMass
  omega

theorem at_prime {n : ℕ} (hp : (n+1).Prime) :
    candidateMass n = primes (n+1 : ℕ) := by
  let S := (Finset.Icc (2:ℤ) n).filter (fun k => k.toNat.Prime)
  let z : ℤ := (n:ℤ)+1
  have hz : z.toNat.Prime := by simpa [z] using hp
  have zlo : 2 ≤ z := by have := hp.two_le; dsimp [z]; omega
  have decomp : (Finset.Icc (2:ℤ) z).filter (fun k => k.toNat.Prime) = insert z S := by
    ext k
    simp only [S, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
    by_cases eq : k = z
    · subst k
      simp [hz, zlo]
    · dsimp [z] at eq ⊢
      constructor
      · rintro ⟨⟨h, h'⟩, pk⟩
        exact Or.inr ⟨⟨h, by omega⟩, pk⟩
      · rintro (rfl | ⟨⟨h,h'⟩,pk⟩)
        · contradiction
        · exact ⟨⟨h, by omega⟩, pk⟩
  have absent : z ∉ S := by simp [S, z]
  change (∑ k ∈ S, k) + (n:ℤ) + 1 = ∑ k ∈ (Finset.Icc (2:ℤ) z).filter _, k
  rw [decomp, Finset.sum_insert absent]
  dsimp [z]
  ring

/-- Only one terminal integer can realize an interpolated mass. -/
theorem prime_hit_iff {n : ℕ} {y : ℤ} (candidate : y = candidateMass n) :
    (∃ p : ℕ, p.Prime ∧ y = primes p) ↔ (n+1).Prime := by
  constructor
  · rintro ⟨p, hp, mass⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    have same : candidateMass n = candidateMass k := candidate.symm.trans (mass.trans (at_prime hp).symm)
    exact strict_candidate.injective same ▸ hp
  · intro hp
    exact ⟨n+1, hp, candidate.trans (at_prime hp)⟩

/-- The official uniqueness question is equivalent to a divisor covering
statement on the unique candidate whenever the interpolation actually hits. -/
theorem divisor_cover_iff :
    integerSums ∩ nonprimeSums ∩ primeSums = {28} ↔
    ∀ t b n : ℕ, 1200 < b → ¬ b.Prime → total t = others b → t ≠ 7 →
      0 < n → total t = candidateMass n →
      ∃ q : ℕ, q.Prime ∧ q^2 ≤ n+1 ∧ q ∣ n+1 := by
  rw [large_endpoint_criterion]
  constructor
  · intro solved t b n large hb lower other pos candidate
    have composite : ¬ (n+1).Prime := by
      intro hp
      have upper := candidate.trans (at_prime hp)
      apply other
      apply solved t b (n+1) large hb hp
      · nlinarith only [twice_total t, twice_total b, partition (b:ℤ), lower]
      · nlinarith only [twice_total t, upper]
    exact ⟨(n+1).minFac, Nat.minFac_prime (by omega),
      Nat.minFac_sq_le_self (by omega) composite, Nat.minFac_dvd _⟩
  · intro cover t b p large hb hp factor square
    by_contra other
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    have pos : 0 < n := by have := hp.two_le; omega
    have lower : total t = others b := by
      nlinarith only [twice_total t, twice_total b, partition (b:ℤ), factor]
    have upper : total t = primes (n+1 : ℕ) := by nlinarith only [twice_total t, square]
    rcases cover t b n large hb lower other pos (upper.trans (at_prime hp).symm) with
      ⟨q, hq, small, divisor⟩
    have eq := (Nat.prime_dvd_prime_iff_eq hq hp).mp divisor
    have qlo := hq.two_le
    nlinarith

#print axioms prime_hit_iff
#print axioms divisor_cover_iff

end OMA.S_mo_212985.TerminalCandidate
