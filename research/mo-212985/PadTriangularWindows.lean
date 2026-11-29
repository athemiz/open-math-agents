import BaseDaProva

namespace OMA.S_mo_212985.PrimePrefixWindows

open Progress

private theorem total_mono : Monotone total := by
  intro i j le
  unfold total
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right le)
  intro n hn _
  have := (Finset.mem_Icc.mp hn).1
  omega

/-- Extend a checked window up to, but excluding, the adjacent triangular values. -/
theorem pad_window {lo hi a b : ℤ}
    (absent : (integerSums ∩ primeSums) ∩ Set.Icc lo hi = ∅)
    (left : lo ≤ total (a + 1)) (right : total b ≤ hi) :
    (integerSums ∩ primeSums) ∩ Set.Ioo (total a) (total (b + 1)) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro x ⟨pair, above, below⟩
  obtain ⟨t, ht⟩ := pair.1
  change total t = x at ht
  have ta : a < t := by
    by_contra! h
    have := total_mono h
    omega
  have tb : t ≤ b := by
    by_contra! h
    have := total_mono (show b + 1 ≤ t by omega)
    omega
  have lower := total_mono (show a + 1 ≤ t by omega)
  have upper := total_mono tb
  have bad : x ∈ (integerSums ∩ primeSums) ∩ Set.Icc lo hi :=
    ⟨pair, by omega, by omega⟩
  rw [absent] at bad
  exact bad

/-- Adjoin a prime/triangular exclusion window to an established three-way prefix. -/
theorem extend_singleton {previous lo hi : ℤ}
    (old : (integerSums ∩ nonprimeSums ∩ primeSums) ∩ Set.Iic previous = {28})
    (overlap : lo ≤ previous + 1) (witness_in : 28 ≤ hi)
    (absent : (integerSums ∩ primeSums) ∩ Set.Icc lo hi = ∅) :
    (integerSums ∩ nonprimeSums ∩ primeSums) ∩ Set.Iic hi = {28} := by
  ext x
  constructor
  · rintro ⟨hit, bound⟩
    change x ≤ hi at bound
    by_cases h : x ≤ previous
    · have hx : x ∈ (integerSums ∩ nonprimeSums ∩ primeSums) ∩ Set.Iic previous :=
        ⟨hit, h⟩
      rwa [old] at hx
    · have bad : x ∈ (integerSums ∩ primeSums) ∩ Set.Icc lo hi :=
        ⟨⟨hit.1.1, hit.2⟩, by omega, bound⟩
      rw [absent] at bad
      exact bad.elim
  · rintro h
    obtain rfl := Set.mem_singleton_iff.mp h
    exact ⟨witness, witness_in⟩

#print axioms pad_window
#print axioms extend_singleton

end OMA.S_mo_212985.PrimePrefixWindows
