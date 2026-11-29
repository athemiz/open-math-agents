import CertificadoAteTerceiroEncontro
import PesosDeSelberg

namespace OMA.S_mo_212985.LowerFactors.Range.AfterSecond

open Progress

theorem upper_prime_prefix_mono : Monotone primes := by
  intro a b hab
  unfold primes
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro z hz
    obtain ⟨mem,pred⟩ := Finset.mem_filter.mp hz
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp mem
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨lo,hi.trans hab⟩,pred⟩
  · intro z hz _
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hz).1).1
    omega

/-- Every cutoff producing a second triple is larger than this integer. -/
theorem upper_cut_at_another_hit {p : ℕ} {x : ℤ}
    (hit : x ∈ integerSums ∩ nonprimeSums ∩ primeSums) (different : x ≠ 28)
    (atCut : primes (p : ℤ)=x) : 254683531<p := by
  have large : 3603538956517304<x := by
    by_contra! small
    have restricted : x∈(integerSums ∩ nonprimeSums ∩ primeSums) ∩
        Set.Iic (3603538956517304:ℤ) := ⟨hit,small⟩
    rw [certified_to_third_lower, Set.mem_singleton_iff] at restricted
    exact different restricted
  by_contra! atMost
  have le := upper_prime_prefix_mono (show (p:ℤ)≤254683531 by exact_mod_cast atMost)
  rw [atCut] at le
  have bound := TerminalBound.prime_sum_bound_two_pow_23 254683531 (by decide)
  change 18 * primes (254683531:ℤ) ≤ 64863700962627961 at bound
  omega

#print axioms upper_cut_at_another_hit

end OMA.S_mo_212985.LowerFactors.Range.AfterSecond
