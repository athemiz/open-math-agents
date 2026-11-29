import AuditBeyondSixthCoverage
import PadTriangularWindows

namespace OMA.S_mo_212985.LowerFactors.Range.AfterSixthExtension

open Progress

/-- Move a checked upper bound to the integer before the next triangular value. -/
private theorem round_singleton {old top n : ℤ}
    (previous : (integerSums ∩ nonprimeSums ∩ primeSums) ∩ Set.Iic old = {28})
    (order : old ≤ top) (includes_witness : 28 ≤ top)
    (left : total n ≤ old) (right : top < total (n+1)) :
    (integerSums ∩ nonprimeSums ∩ primeSums) ∩ Set.Iic top = {28} := by
  have empty : (integerSums ∩ primeSums) ∩ Set.Icc (old + 1) old = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro x ⟨_, lower, upper⟩
    change old + 1 ≤ x at lower
    change x ≤ old at upper
    omega
  have gap := PrimePrefixWindows.pad_window (a := n) (b := n) empty (by omega) left
  have absent : (integerSums ∩ primeSums) ∩ Set.Icc (old + 1) top = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro x ⟨pair, lower, upper⟩
    change old + 1 ≤ x at lower
    change x ≤ top at upper
    have hx : x ∈ (integerSums ∩ primeSums) ∩ Set.Ioo (total n) (total (n+1)) :=
      ⟨pair, by omega, upper.trans_lt right⟩
    rw [gap] at hx
    exact hx
  exact PrimePrefixWindows.extend_singleton previous (le_refl _) includes_witness absent

theorem next_triangle_interval :
    total (648546423 : ℤ) = 210306231717320676 ∧ total (648546423 + 1 : ℤ) = 210306232365867100 := by
  have h := twice_total 648546423
  have h' := twice_total 648546424
  norm_num at h h' ⊢
  constructor
  · omega
  · omega

theorem certified_rounded_bound :
    (integerSums ∩ nonprimeSums ∩ primeSums) ∩ Set.Iic (210306232365867099 : ℤ) = {28} := by
  refine round_singleton (n := 648546423) certified_exact_bound ?_ ?_ ?_ ?_
  · decide
  · decide
  · rw [next_triangle_interval.1]
    decide
  · rw [next_triangle_interval.2]
    decide

#print axioms next_triangle_interval
#print axioms certified_rounded_bound

end OMA.S_mo_212985.LowerFactors.Range.AfterSixthExtension
