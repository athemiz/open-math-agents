import Mathlib

namespace OMA.S_mo_212985.RatioFrontier

/-- The centered square at an upper cutoff is `A`; the corresponding lower
floor at the same mass has centered square `B`, with `B < A`.
The two normalized monotonicities compare a later common centered square `Y`
with these anchors. The conclusion is a strict bound on the later rank ratio. -/
theorem later_ratio {I J i j A B Y : ℕ}
    (hi : 0 < i) (hJ : 0 < J) (mass : B < A)
    (prime_order : A * i^2 ≤ Y * I^2)
    (nonprime_order : Y * J^2 ≤ B * j^2) : J*i < j*I := by
  have hs : B * (J*i)^2 < B * (j*I)^2 := by
    calc
      B * (J*i)^2 = (B * i^2) * J^2 := by ring
      _ < (A * i^2) * J^2 :=
        Nat.mul_lt_mul_of_pos_right
          (Nat.mul_lt_mul_of_pos_right mass (pow_pos hi 2)) (pow_pos hJ 2)
      _ ≤ (Y * I^2) * J^2 := Nat.mul_le_mul_right _ prime_order
      _ = (Y * J^2) * I^2 := by ring
      _ ≤ (B * j^2) * I^2 := Nat.mul_le_mul_right _ nonprime_order
      _ = B * (j*I)^2 := by ring
  by_contra! h
  exact (not_lt_of_ge (Nat.mul_le_mul_left B (Nat.pow_le_pow_left h 2))) hs

/-- If the rational frontier `J/I` is at least `a/b`, then a later rank pair
cannot satisfy `j/i ≤ a/b`. -/
theorem exclude_bounded_ratio {I J i j a b : ℕ}
    (hb : 0 < b) (frontier : a*I ≤ b*J) (later : J*i < j*I) : a*i < b*j := by
  have cross : (a*i)*I < (b*j)*I := calc
    (a*i)*I = (a*I)*i := by ring
    _ ≤ (b*J)*i := Nat.mul_le_mul_right _ frontier
    _ = b*(J*i) := by ring
    _ < b*(j*I) := Nat.mul_lt_mul_of_pos_left later hb
    _ = (b*j)*I := by ring
  by_contra! h
  exact (not_lt_of_ge (Nat.mul_le_mul_right I h)) cross

theorem checked_mass_frontiers :
    (18_435_588_570_501_080_844_866 : ℕ) < 18_435_588_570_550_705_915_361 ∧
    (134_404_278_972_960_616_330_963 : ℕ) < 134_404_278_972_973_663_188_258 := by norm_num

theorem checked_ratio_frontiers :
    (5 : ℕ) * 37_607_912_036 < 188_050_243_632 ∧
    (10 : ℕ) * 480_546_138_652 < 51 * 94_312_420_507 ∧
    (51 : ℕ) * 99_625_495_641 < 10 * 508_175_602_622 := by norm_num

#print axioms later_ratio
#print axioms exclude_bounded_ratio
#print axioms checked_mass_frontiers
#print axioms checked_ratio_frontiers

end OMA.S_mo_212985.RatioFrontier
