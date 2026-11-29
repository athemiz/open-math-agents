import Certificado305Milhoes

namespace OMA.S_mo_212985.LowerFactors.Range.FifthBoundary

open Progress

/-- Transfer an interval of checked nonprime cutoffs to the original integer sets. -/
theorem extend_over_clear_cutoffs {start finish ps : ℕ} {old top : ℤ}
    (previous : (integerSums ∩ nonprimeSums ∩ primeSums) ∩ Set.Iic old = {28})
    (nonneg : 0 ≤ old) (includes_witness : 28 ≤ top)
    (at_start : others (start : ℤ) ≤ old)
    (past_finish : top < others ((finish : ℤ) + 1))
    (state : State start finish ps) :
    (integerSums ∩ nonprimeSums ∩ primeSums) ∩ Set.Iic top = {28} := by
  ext x
  constructor
  · rintro ⟨hit, limit⟩
    change x ≤ top at limit
    by_cases earlier : x ≤ old
    · have hx : x ∈ (integerSums ∩ nonprimeSums ∩ primeSums) ∩ Set.Iic old := ⟨hit, earlier⟩
      rwa [previous] at hx
    obtain ⟨⟨⟨t, ht⟩, b, np, hb⟩, _⟩ := hit
    change total t = x at ht
    change x = others b at hb
    have lo : (start : ℤ) < b := by
      by_contra! h
      have bound := nonprimePrefixMonotone h
      omega
    have hi : b ≤ (finish : ℤ) := by
      by_contra! h
      have bound := nonprimePrefixMonotone (show (finish : ℤ) + 1 ≤ b by omega)
      omega
    have tpos : 0 ≤ t := by
      by_contra! h
      have zero : total t = 0 := by simp [total, Finset.Icc_eq_empty_of_lt (show t < 1 by omega)]
      omega
    have bt : (b.toNat : ℤ) = b := Int.toNat_of_nonneg (by omega)
    have tt : (t.toNat : ℤ) = t := Int.toNat_of_nonneg tpos
    exact False.elim (state.clear b.toNat (by omega) (by omega) np t.toNat (by rw [bt, tt, ←hb, ht]))
  · intro h
    obtain rfl := Set.mem_singleton_iff.mp h
    exact ⟨witness, includes_witness⟩

theorem singleton_before_fifth_of_state (state : State 305000000 419791180 4555414934306181)
    (at_fifth : others (419791181 : ℤ) = total (408795555 : ℤ)) :
    (integerSums ∩ nonprimeSums ∩ primeSums) ∩ Set.Iic (83556903098276789 : ℤ) = {28} := by
  apply extend_over_clear_cutoffs FourthBoundary.singleton_through_fourth (by decide) (by decide) _ _ state
  · change others (305000000 : ℤ) ≤ 44067383554687502
    rw [FourthBoundary.endpoint_305m Fourth.checked_after_fourth]
    decide
  · change 83556903098276789 < others (419791181 : ℤ)
    rw [at_fifth]
    have h := twice_total 408795555
    norm_num at h
    omega

#print axioms extend_over_clear_cutoffs
#print axioms singleton_before_fifth_of_state

theorem singleton_past_fifth_of_skip
    (previous : (integerSums ∩ nonprimeSums ∩ primeSums) ∩ Set.Iic (83556903098276789 : ℤ) = {28})
    (skip : (83556903098276790 : ℤ) ∉ primeSums) :
    (integerSums ∩ nonprimeSums ∩ primeSums) ∩ Set.Iic (83556903507072345 : ℤ) = {28} := by
  have mono : Monotone total := by
    intro i j le
    unfold total
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.Icc_subset_Icc_right le
    · intro n hn _
      have := (Finset.mem_Icc.mp hn).1
      omega
  have current := twice_total 408795555
  have next := twice_total 408795556
  norm_num at current next
  ext x
  constructor
  · rintro ⟨hit, limit⟩
    change x ≤ 83556903507072345 at limit
    by_cases earlier : x ≤ 83556903098276789
    · have hx : x ∈ (integerSums ∩ nonprimeSums ∩ primeSums) ∩ Set.Iic (83556903098276789 : ℤ) :=
        ⟨hit, earlier⟩
      rwa [previous] at hx
    obtain ⟨t, ht⟩ := hit.1.1
    change total t = x at ht
    by_cases small : t ≤ 408795555
    · have bound := mono small
      have hx : x = 83556903098276790 := by omega
      exact False.elim (skip (hx ▸ hit.2))
    · have bound := mono (show 408795556 ≤ t by omega)
      omega
  · intro h
    obtain rfl := Set.mem_singleton_iff.mp h
    exact ⟨witness, by decide⟩

#print axioms singleton_past_fifth_of_skip

end OMA.S_mo_212985.LowerFactors.Range.FifthBoundary
