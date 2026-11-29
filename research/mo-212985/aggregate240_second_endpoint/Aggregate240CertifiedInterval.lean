import Aggregate240SecondBracket
import CertificadoDepoisDoEncontro

namespace OMA.S_mo_212985.LowerFactors.Range.AfterSecond

open Progress BitSieve.Certified

private theorem through_jump {x : ℤ} (low : 1604393353172780 < x)
    (high : x ≤ 1604393495162323) : x ∉ primeSums := by
  apply AfterFirst.strict_prime_gap (n := 245648638)
  · rw [aggregate_second_bracket.1]; omega
  · change x < primes 245648639
    rw [aggregate_second_bracket.2]; omega

theorem second_skipped : (1604393353172781 : ℤ) ∉ primeSums :=
  through_jump (by decide) (by decide)

theorem second_lower_pair :
    others (58350828 : ℤ) = 1604393353172781 ∧
    total (56646153 : ℤ) = 1604393353172781 ∧
    (1604393353172781 : ℤ) ∉ primeSums :=
  ⟨AfterFirst.following.1, AfterFirst.following.2, second_skipped⟩

private theorem total_mono : Monotone total := by
  intro a b hab
  unfold total
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n hn
    obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp hn
    exact Finset.mem_Icc.mpr ⟨lo, hi.trans hab⟩
  · intro n hn _
    have := (Finset.mem_Icc.mp hn).1
    omega

private theorem strict_triangular_gap {t x : ℤ}
    (low : total t < x) (high : x < total (t + 1)) : x ∉ integerSums := by
  rintro ⟨q, eq⟩
  change total q = x at eq
  rcases le_or_gt q t with left | right
  · have := total_mono left
    omega
  · have := total_mono (show t + 1 ≤ q by omega)
    omega

private theorem composite_step {n : ℕ} (np : ¬(n + 1).Prime) :
    others ((n + 1 : ℕ) : ℤ) = others (n : ℤ) + n + 1 := by
  have same : primes ((n + 1 : ℕ) : ℤ) = primes (n : ℤ) := by
    rw [TerminalPrimePower.primes_eq_sum_primesLE, TerminalPrimePower.primes_eq_sum_primesLE,
      Nat.primesLE_succ, if_neg np]
  have first := partition (n : ℤ)
  have next := partition ((n + 1 : ℕ) : ℤ)
  have firstTri := twice_total n
  have nextTri := twice_total (n + 1)
  push_cast at same next nextTri ⊢
  nlinarith only [same, first, next, firstTri, nextTri]

private theorem local_nonprime_prefixes :
    others (58350829 : ℤ) = 1604393411523610 ∧
    others (58350830 : ℤ) = 1604393469874440 ∧
    others (58350831 : ℤ) = 1604393528225271 ∧
    others (58350832 : ℤ) = 1604393586576103 := by
  have s1 := composite_step (n := 58350828)
    (Nat.not_prime_mul (a := 47) (b := 1241507) (by decide) (by decide))
  have s2 := composite_step (n := 58350829)
    (Nat.not_prime_mul (a := 2) (b := 29175415) (by decide) (by decide))
  have s3 := composite_step (n := 58350830)
    (Nat.not_prime_mul (a := 3) (b := 19450277) (by decide) (by decide))
  have s4 := composite_step (n := 58350831)
    (Nat.not_prime_mul (a := 2) (b := 29175416) (by decide) (by decide))
  norm_num at s1 s2 s3 s4
  have base := AfterFirst.following.1
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem local_triangular_prefixes :
    total (56646154 : ℤ) = 1604393409818935 ∧
    total (56646155 : ℤ) = 1604393466465090 ∧
    total (56646156 : ℤ) = 1604393523111246 ∧
    total (56646157 : ℤ) = 1604393579757403 := by
  have t1 := twice_total 56646154
  have t2 := twice_total 56646155
  have t3 := twice_total 56646156
  have t4 := twice_total 56646157
  norm_num at t1 t2 t3 t4
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- The four succeeding nonprime cuts exclude new triangular nonprime sums below the last cut. -/
theorem no_new_lower_pair {x : ℤ} (low : 1604393353172781 < x)
    (high : x ≤ 1604393586576102) : x ∉ integerSums ∩ nonprimeSums := by
  rintro ⟨tri, b, _, h⟩
  change x = others b at h
  have after : (58350828 : ℤ) < b := by
    by_contra! before
    have bound := nonprimePrefixMonotone before
    rw [AfterFirst.following.1, ← h] at bound
    omega
  obtain ⟨c1, c2, c3, c4⟩ := local_nonprime_prefixes
  have before : b < 58350832 := by
    by_contra! beyond
    have bound := nonprimePrefixMonotone beyond
    rw [c4, ← h] at bound
    omega
  obtain ⟨t1, t2, t3, t4⟩ := local_triangular_prefixes
  have cases : b = 58350829 ∨ b = 58350830 ∨ b = 58350831 := by omega
  rcases cases with rfl | rfl | rfl
  · rw [c1] at h
    apply strict_triangular_gap (t := 56646154) _ _ tri
    · rw [t1]; omega
    · change x < total 56646155
      rw [t2]; omega
  · rw [c2] at h
    apply strict_triangular_gap (t := 56646155) _ _ tri
    · rw [t2]; omega
    · change x < total 56646156
      rw [t3]; omega
  · rw [c3] at h
    apply strict_triangular_gap (t := 56646156) _ _ tri
    · rw [t3]; omega
    · change x < total 56646157
      rw [t4]; omega

theorem certified_through_prime_jump :
    (integerSums ∩ nonprimeSums ∩ primeSums) ∩ Set.Iic (1604393495162323 : ℤ) = {28} := by
  ext x
  constructor
  · rintro ⟨hit, cap⟩
    change x ≤ 1604393495162323 at cap
    by_cases low : x ≤ 1604393353172780
    · have prior : x ∈ (integerSums ∩ nonprimeSums ∩ primeSums) ∩
          Set.Iic (1604393353172780 : ℤ) := ⟨hit, low⟩
      rwa [AfterFirst.certified_interval] at prior
    · exact False.elim (through_jump (by omega) cap hit.2)
  · intro hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact ⟨witness, by decide⟩

theorem certified_interval :
    (integerSums ∩ nonprimeSums ∩ primeSums) ∩ Set.Iic (1604393586576102 : ℤ) = {28} := by
  ext x
  constructor
  · rintro ⟨hit, cap⟩
    change x ≤ 1604393586576102 at cap
    by_cases low : x ≤ 1604393495162323
    · have prior : x ∈ (integerSums ∩ nonprimeSums ∩ primeSums) ∩
          Set.Iic (1604393495162323 : ℤ) := ⟨hit, low⟩
      rwa [certified_through_prime_jump] at prior
    · exact False.elim (no_new_lower_pair (by omega) cap hit.1)
  · intro hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact ⟨witness, by decide⟩

#print axioms second_skipped
#print axioms second_lower_pair
#print axioms no_new_lower_pair
#print axioms certified_through_prime_jump
#print axioms certified_interval
#print axioms AfterFirst.certified_interval
#print axioms AfterFirst.following
#print axioms AfterFirst.strict_prime_gap

end OMA.S_mo_212985.LowerFactors.Range.AfterSecond
