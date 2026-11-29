import OMAStatements.S_mo_212985

/-! The three prefix-sum ranges when the empty prefix is allowed. -/

namespace OMA.S_mo_212985.OeisEmptyPrefix

open scoped BigOperators

/-- A prime endpoint as in the original statement, or endpoint zero for the empty prefix. -/
def primeSumsWithEmpty : Set ℤ :=
  {s | ∃ n : ℤ, (n = 0 ∨ n.toNat.Prime) ∧
    s = ∑ k ∈ (Finset.Icc 2 n).filter (fun k => k.toNat.Prime), k}

/-- The integer and nonprime ranges already contain their empty prefixes. -/
def intersectionWithEmpty : Set ℤ := integerSums ∩ nonprimeSums ∩ primeSumsWithEmpty

theorem zero_mem_integerSums : (0 : ℤ) ∈ integerSums := by
  refine ⟨0, ?_⟩
  norm_num

theorem zero_mem_nonprimeSums : (0 : ℤ) ∈ nonprimeSums := by
  refine ⟨0, by decide, ?_⟩
  norm_num

theorem zero_not_mem_primeSums : (0 : ℤ) ∉ primeSums := by
  rintro ⟨n, hn, hs⟩
  have hn' := hn.two_le
  have hn2 : (2 : ℤ) ≤ n := by omega
  have hmem : (2 : ℤ) ∈ (Finset.Icc 2 n).filter (fun k : ℤ => k.toNat.Prime) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hn2⟩, ?_⟩
    decide
  have hpos : 0 < ∑ k ∈ (Finset.Icc 2 n).filter (fun k : ℤ => k.toNat.Prime), k := by
    refine Finset.sum_pos' (fun k hk => ?_) ⟨2, hmem, by decide⟩
    have h := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
    omega
  omega

theorem zero_not_mem_original : (0 : ℤ) ∉ integerSums ∩ nonprimeSums ∩ primeSums :=
  fun h => zero_not_mem_primeSums h.2

theorem primeSumsWithEmpty_eq : primeSumsWithEmpty = insert 0 primeSums := by
  ext s
  change (∃ n : ℤ, (n = 0 ∨ n.toNat.Prime) ∧
    s = ∑ k ∈ (Finset.Icc 2 n).filter (fun k => k.toNat.Prime), k) ↔ _
  rw [Set.mem_insert_iff]
  constructor
  · rintro ⟨n, hzero | hprime, hs⟩
    · subst n
      exact Or.inl (by simpa using hs)
    · exact Or.inr ⟨n, hprime, hs⟩
  · rintro (rfl | ⟨n, hprime, hs⟩)
    · exact ⟨0, Or.inl rfl, by norm_num⟩
    · exact ⟨n, Or.inr hprime, hs⟩

theorem intersectionWithEmpty_eq :
    intersectionWithEmpty = insert 0 (integerSums ∩ nonprimeSums ∩ primeSums) := by
  unfold intersectionWithEmpty
  rw [primeSumsWithEmpty_eq]
  ext s
  simp only [Set.mem_inter_iff, Set.mem_insert_iff]
  constructor
  · rintro ⟨⟨hi, hn⟩, hzero | hp⟩
    · exact Or.inl hzero
    · exact Or.inr ⟨⟨hi, hn⟩, hp⟩
  · rintro (rfl | ⟨⟨hi, hn⟩, hp⟩)
    · exact ⟨⟨zero_mem_integerSums, zero_mem_nonprimeSums⟩, Or.inl rfl⟩
    · exact ⟨⟨hi, hn⟩, Or.inr hp⟩

theorem zero_mem_intersectionWithEmpty : (0 : ℤ) ∈ intersectionWithEmpty := by
  rw [intersectionWithEmpty_eq]
  exact Set.mem_insert _ _

theorem intersectionWithEmpty_ne_singleton : intersectionWithEmpty ≠ ({28} : Set ℤ) := by
  intro h
  have hz := zero_mem_intersectionWithEmpty
  rw [h] at hz
  norm_num at hz

theorem original_iff_intersectionWithEmpty :
    (integerSums ∩ nonprimeSums ∩ primeSums = ({28} : Set ℤ)) ↔
      intersectionWithEmpty = ({0, 28} : Set ℤ) := by
  rw [intersectionWithEmpty_eq]
  constructor
  · intro h
    rw [h]
  · intro h
    ext s
    constructor
    · intro hs
      have hmem := Set.mem_insert_of_mem (0 : ℤ) hs
      rw [h, Set.mem_insert_iff] at hmem
      rcases hmem with hzero | h28
      · subst s
        exact (zero_not_mem_original hs).elim
      · exact h28
    · intro hs
      have hmem : s ∈ insert 0 (integerSums ∩ nonprimeSums ∩ primeSums) := by
        rw [h]
        exact Set.mem_insert_of_mem _ hs
      rcases Set.mem_insert_iff.mp hmem with hzero | horiginal
      · have hs28 := Set.mem_singleton_iff.mp hs
        omega
      · exact horiginal

#print axioms zero_not_mem_original
#print axioms intersectionWithEmpty_eq
#print axioms intersectionWithEmpty_ne_singleton
#print axioms original_iff_intersectionWithEmpty

end OMA.S_mo_212985.OeisEmptyPrefix
