import Mathlib.Tactic
import Mathlib.Tactic.NormNum.LegendreSymbol

namespace MO212985.TrezeValores

/-- The thirteen documented common prefix values from A154587 used in the audit. -/
def observed : List ℤ :=
  [5, 28, 71208, 74139, 9260197734, 12374540078, 7574780746329,
   11101148723618, 102581905748236, 3325997869054417, 2886018916559052244845,
   46437379006448216748610, 120197329614203475099994]

private instance : Fact (Nat.Prime 103307) := ⟨by norm_num⟩

theorem common_nonresidue {Y : ℤ} (mem : Y ∈ observed) (other : Y ≠ 28) :
    legendreSym 103307 (8*Y+1) = -1 := by
  simp only [observed, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst Y
  all_goals first | contradiction | norm_num

/-- On the specified list the only triangular value is 28. The membership
hypothesis is finite evidence and is not asserted for every genuine overlap. -/
theorem triangular_on_list {Y : ℤ} (mem : Y ∈ observed) :
    (∃ t : ℤ, 2*Y = t*(t+1)) ↔ Y = 28 := by
  constructor
  · rintro ⟨t, ht⟩
    by_contra other
    have noSquare := (legendreSym.eq_neg_one_iff 103307).mp (common_nonresidue mem other)
    apply noSquare
    have root : 8*Y+1 = (2*t+1)*(2*t+1) := by linear_combination 4*ht
    refine ⟨((2*t+1 : ℤ) : ZMod 103307), ?_⟩
    simpa only [Int.cast_mul] using congrArg (fun v : ℤ => (v : ZMod 103307)) root
  · rintro rfl
    exact ⟨7, by norm_num⟩

#print axioms common_nonresidue
#print axioms triangular_on_list

end MO212985.TrezeValores
