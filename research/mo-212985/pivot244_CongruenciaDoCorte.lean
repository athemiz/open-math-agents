import BaseDaProva
import Mathlib.Data.Int.ModEq

namespace OMA.S_mo_212985.PivotCut

open Progress

private theorem neighboring_totals {t : ℤ} (ht : 1 ≤ t) :
    total (t - 1) = total t - t ∧ total (t + 1) = total t + t + 1 := by
  have prev := twice_total (t - 1).toNat
  have base := twice_total t.toNat
  have next := twice_total (t + 1).toNat
  rw [Int.toNat_of_nonneg (show 0 ≤ t - 1 by omega)] at prev
  rw [Int.toNat_of_nonneg (show 0 ≤ t by omega)] at base
  rw [Int.toNat_of_nonneg (show 0 ≤ t + 1 by omega)] at next
  exact ⟨by linarith only [prev, base], by linarith only [base, next]⟩

theorem cutoff_above_pivot {t B : ℤ} (ht : 2 ≤ t) (caught : total t ≤ others B) : t < B := by
  by_contra! hB
  have below : others B ≤ others t := by
    unfold others
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n hn
      obtain ⟨bounds, composite⟩ := Finset.mem_filter.mp hn
      obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp bounds
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨lo, hi.trans hB⟩, composite⟩
    · intro n hn _
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
      omega
  have positive : (2 : ℤ) ≤ primes t := by
    unfold primes
    apply Finset.single_le_sum (f := fun n : ℤ => n) _
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, ht⟩, by decide⟩)
    intro n hn
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    omega
  linarith only [partition t, below, positive, caught]

theorem sum_excesses (t B p : ℤ) :
    primes p - primes B + total B - 2 * total t =
      (others B - total t) + (primes p - total t) := by
  linarith only [partition B]

/-- Two gaps force the sum of the nonnegative excesses into `[0,B)`.
The prescribed residue modulo `B` is then equivalent to an exact hit. -/
theorem exact_cut_iff {t B p : ℤ} (ht : 2 ≤ t)
    (lower : total t ≤ others B) (upper : total t ≤ primes p) :
    (others B = total t ∧ primes p = total t) ↔
      others B - B < total (t - 1) ∧ primes p < total (t + 1) ∧
      (primes p - primes B + total B - 2 * total t ≡ 0 [ZMOD B]) := by
  have ltB := cutoff_above_pivot ht lower
  obtain ⟨prev, next⟩ := neighboring_totals (show 1 ≤ t by omega)
  constructor
  · rintro ⟨hC, hP⟩
    refine ⟨by omega, by omega, ?_⟩
    rw [sum_excesses, hC, hP, sub_self, add_zero]
  · rintro ⟨leftGap, rightGap, congruence⟩
    have nonnegative : 0 ≤ primes p - primes B + total B - 2 * total t := by
      rw [sum_excesses]
      omega
    have bounded : primes p - primes B + total B - 2 * total t < B := by
      rw [sum_excesses]
      omega
    change (primes p - primes B + total B - 2 * total t) % B = 0 % B at congruence
    rw [Int.emod_eq_of_lt nonnegative bounded, Int.zero_emod, sum_excesses] at congruence
    exact ⟨by omega, by omega⟩

theorem nonprime_predecessor {B : ℤ} (B0 : 1 ≤ B) (hnp : ¬B.toNat.Prime) :
    others (B - 1) = others B - B := by
  have interval : Finset.Icc (1 : ℤ) B = insert B (Finset.Icc 1 (B - 1)) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have fresh : B ∉ (Finset.Icc (1 : ℤ) (B - 1)).filter (fun n => ¬n.toNat.Prime) := by
    intro h
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).2
    omega
  simp only [others, interval, Finset.filter_insert, if_pos hnp, Finset.sum_insert fresh]
  omega

theorem exact_neighbor_cut_iff {t B p : ℤ} (ht : 2 ≤ t) (hnp : ¬B.toNat.Prime)
    (lower : total t ≤ others B) (upper : total t ≤ primes p) :
    (others B = total t ∧ primes p = total t) ↔
      others (B - 1) < total (t - 1) ∧ primes p < total (t + 1) ∧
      (primes p - primes B + total B - 2 * total t ≡ 0 [ZMOD B]) := by
  have ltB := cutoff_above_pivot ht lower
  rw [nonprime_predecessor (by omega) hnp]
  exact exact_cut_iff ht lower upper

/-- At a triangular pivot, membership in the official intersection is equivalent
to the existence of two cutoffs satisfying the local test. -/
theorem mem_intersection_iff_cut_test {t : ℤ} (ht : 2 ≤ t) :
    total t ∈ integerSums ∩ nonprimeSums ∩ primeSums ↔
      ∃ B p : ℤ, ¬B.toNat.Prime ∧ p.toNat.Prime ∧
        total t ≤ others B ∧ total t ≤ primes p ∧
        others (B - 1) < total (t - 1) ∧ primes p < total (t + 1) ∧
        (primes p - primes B + total B - 2 * total t ≡ 0 [ZMOD B]) := by
  constructor
  · intro hit
    obtain ⟨B, hnp, eqC⟩ := hit.1.2
    obtain ⟨p, hp, eqP⟩ := hit.2
    change total t = others B at eqC
    change total t = primes p at eqP
    exact ⟨B, p, hnp, hp, eqC.le, eqP.le,
      (exact_neighbor_cut_iff ht hnp eqC.le eqP.le).mp ⟨eqC.symm, eqP.symm⟩⟩
  · rintro ⟨B, p, hnp, hp, lower, upper, test⟩
    obtain ⟨eqC, eqP⟩ := (exact_neighbor_cut_iff ht hnp lower upper).mpr test
    exact ⟨⟨⟨t, rfl⟩, ⟨B, hnp, eqC.symm⟩⟩, ⟨p, hp, eqP.symm⟩⟩

#print axioms cutoff_above_pivot
#print axioms sum_excesses
#print axioms exact_cut_iff
#print axioms nonprime_predecessor
#print axioms exact_neighbor_cut_iff
#print axioms mem_intersection_iff_cut_test

end OMA.S_mo_212985.PivotCut
