import NonprimeWindowBounds

namespace OMA.S_mo_212985.NonprimeWindow

open Progress

private def upDifference (t s : ℕ) : ℕ := s * (2 * t + s + 1)

private def downDifference (t s : ℕ) : ℕ := s * (2 * t + 1 - s)

/-- Necessary moment bounds above a fixed triangular cutoff. -/
def possibleUp (b t s : ℕ) : Bool :=
  let d := upDifference t s
  let k := d / (2 * b)
  decide (2 * k * b + k * (k + 1) ≤ d ∧ d ≤ 2 * k * b + 2 * k * (k + 1))

/-- Necessary moment bounds below a fixed triangular cutoff. -/
def possibleDown (b t s : ℕ) : Bool :=
  let d := downDifference t s
  let k := (d + (2 * b - 1)) / (2 * b)
  decide (2 * k * b ≤ d + 2 * (k * (k - 1)) ∧ d + k * (k - 1) ≤ 2 * k * b)

private theorem twice_triangular_difference (t s : ℕ) :
    2 * (total ((t + s : ℕ) : ℤ) - total (t : ℤ)) = (upDifference t s : ℤ) := by
  rw [mul_sub, twice_total, twice_total]
  unfold upDifference
  push_cast
  ring

private theorem down_eq_up {t s : ℕ} (shift : s ≤ t) :
    downDifference t s = upDifference (t - s) s := by
  unfold downDifference upDifference
  congr 1
  omega

private theorem count_le_shift {a t s k : ℕ} (index : t ≤ a)
    (bound : 2 * (k : ℤ) * a + k * (k + 1) ≤ (upDifference t s : ℤ)) : k ≤ s := by
  by_contra! larger
  have larger' : (s : ℤ) < k := by exact_mod_cast larger
  have index' : (t : ℤ) ≤ a := by exact_mod_cast index
  have diff : 0 < ((k : ℤ) - s) * (2 * (a : ℤ) + k + s + 1) :=
    mul_pos (sub_pos.mpr larger') (by positivity)
  have cmp : (s : ℤ) * (2 * (t : ℤ) + s + 1) ≤ s * (2 * (a : ℤ) + s + 1) :=
    mul_le_mul_of_nonneg_left (by linarith only [index']) (by positivity)
  unfold upDifference at bound
  push_cast at bound
  nlinarith only [diff, cmp, bound]

private theorem cast_pred_product (k : ℕ) :
    ((k * (k - 1) : ℕ) : ℤ) = (k : ℤ) * (k - 1) := by
  cases k with
  | zero => norm_num
  | succ k => simp

theorem possibleUp_of_hits {b b' t s : ℕ} (large : 4 ≤ b) (order : b ≤ b')
    (nonprime : ¬ b'.Prime) (index : t ≤ b) (small : s * (s + 1) < b)
    (first : others (b : ℤ) = total (t : ℤ))
    (second : others (b' : ℤ) = total ((t + s : ℕ) : ℤ)) :
    possibleUp b t s = true := by
  obtain ⟨k, ⟨lower, upper⟩, _⟩ := end_bounds large order nonprime
  rw [first, second, twice_triangular_difference] at lower upper
  have count := count_le_shift index lower
  have smallCount : k * (k + 1) < b :=
    lt_of_le_of_lt (Nat.mul_le_mul count (Nat.succ_le_succ count)) small
  have lowerNat : 2 * k * b + k * (k + 1) ≤ upDifference t s := by exact_mod_cast lower
  have upperNat : upDifference t s ≤ 2 * k * b + 2 * k * (k + 1) := by exact_mod_cast upper
  have floor : upDifference t s / (2 * b) = k := by
    apply Nat.div_eq_of_lt_le
    · calc
        k * (2 * b) = 2 * k * b := by ring
        _ ≤ 2 * k * b + k * (k + 1) := Nat.le_add_right _ _
        _ ≤ upDifference t s := lowerNat
    · calc
        upDifference t s ≤ 2 * k * b + 2 * k * (k + 1) := upperNat
        _ = 2 * k * b + 2 * (k * (k + 1)) := by ring
        _ < 2 * k * b + 2 * b := by omega
        _ = (k + 1) * (2 * b) := by ring
  simpa [possibleUp, floor] using And.intro lowerNat upperNat

theorem possibleDown_of_hits {b b' t s : ℕ} (large : 4 ≤ b') (order : b' ≤ b)
    (nonprime : ¬ b.Prime) (index : t - s ≤ b') (shift : s ≤ t) (small : s * (s + 1) < b)
    (first : others (b' : ℤ) = total ((t - s : ℕ) : ℤ))
    (second : others (b : ℤ) = total (t : ℤ)) :
    possibleDown b t s = true := by
  have eq : 2 * (others (b : ℤ) - others (b' : ℤ)) = (upDifference (t - s) s : ℤ) := by
    rw [first, second, ← twice_triangular_difference, Nat.sub_add_cancel shift]
  obtain ⟨k, ⟨forward, _⟩, ⟨lower, upper⟩, _⟩ := end_bounds large order nonprime
  rw [eq] at forward lower upper
  have count := count_le_shift index forward
  have smallCount : k * (k + 1) < b :=
    lt_of_le_of_lt (Nat.mul_le_mul count (Nat.succ_le_succ count)) small
  have smallPred : k * (k - 1) < b :=
    lt_of_le_of_lt (Nat.mul_le_mul_left k (by omega)) smallCount
  rw [← down_eq_up shift] at lower upper
  have lowerInt : (2 : ℤ) * k * b ≤ (downDifference t s : ℤ) + 2 * (k * (k - 1) : ℕ) := by
    rw [cast_pred_product]
    linarith only [lower]
  have upperInt : (downDifference t s : ℤ) + (k * (k - 1) : ℕ) ≤ (2 : ℤ) * k * b := by
    rw [cast_pred_product]
    linarith only [upper]
  have lowerNat : 2 * k * b ≤ downDifference t s + 2 * (k * (k - 1)) := by exact_mod_cast lowerInt
  have upperNat : downDifference t s + k * (k - 1) ≤ 2 * k * b := by exact_mod_cast upperInt
  have ceiling : (downDifference t s + (2 * b - 1)) / (2 * b) = k := by
    apply Nat.div_eq_of_lt_le
    · calc
        k * (2 * b) = 2 * k * b := by ring
        _ ≤ downDifference t s + 2 * (k * (k - 1)) := lowerNat
        _ ≤ downDifference t s + (2 * b - 1) := by omega
    · calc
        downDifference t s + (2 * b - 1) < 2 * k * b + 2 * b := by omega
        _ = (k + 1) * (2 * b) := by ring
  simpa [possibleDown, ceiling] using And.intro lowerNat upperNat

#print axioms possibleUp_of_hits
#print axioms possibleDown_of_hits

end OMA.S_mo_212985.NonprimeWindow
