import IndependenciaPorGraus
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.FieldTheory.Finite.Basic

namespace OMA.S_mo_212985.FactorialSeries

open Polynomial
open scoped BigOperators

private noncomputable def truncate (l : ℕ) (c : ℕ → ZMod l) : Polynomial (ZMod l) :=
  ∑ n ∈ Finset.Icc 1 l, Polynomial.monomial n (c n)

/-- The reduction of the first factorial series, truncated in degree l. -/
noncomputable def A (l : ℕ) : Polynomial (ZMod l) :=
  truncate l fun n => (Nat.factorial (n-1) : ZMod l)

/-- The reduction of the second factorial series, with coefficients scaled
by the corresponding power of the inverse of 2. -/
noncomputable def V (l : ℕ) : Polynomial (ZMod l) :=
  truncate l fun n => (2 : ZMod l)⁻¹ ^ (n-1) * (Nat.factorial (n-1) : ZMod l)

private theorem coeff_truncate (l : ℕ) (c : ℕ → ZMod l) (n : ℕ) :
    (truncate l c).coeff n = if n ∈ Finset.Icc 1 l then c n else 0 := by
  classical
  rw [truncate, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq']

private theorem factorial_cast_ne_zero {l m : ℕ} [Fact l.Prime] (hm : m < l) :
    (Nat.factorial m : ZMod l) ≠ 0 := by
  rw [ne_eq, ZMod.natCast_eq_zero_iff, (Fact.out : l.Prime).dvd_factorial]
  omega

private theorem factorial_cast_zero {l m : ℕ} [Fact l.Prime] (hm : l ≤ m) :
    (Nat.factorial m : ZMod l) = 0 :=
  (ZMod.natCast_eq_zero_iff _ _).mpr ((Fact.out : l.Prime).dvd_factorial.mpr hm)

@[simp] theorem A_coeff_zero (l : ℕ) : (A l).coeff 0 = 0 := by
  simp [A, coeff_truncate]

@[simp] theorem V_coeff_zero (l : ℕ) : (V l).coeff 0 = 0 := by
  simp [V, coeff_truncate]

/-- All positive coefficients, including those beyond the truncation,
agree with reduction of the factorial series. -/
theorem A_coeff {l n : ℕ} [Fact l.Prime] (hn : 0 < n) :
    (A l).coeff n = (Nat.factorial (n-1) : ZMod l) := by
  rw [A, coeff_truncate]
  by_cases h : n ≤ l
  · exact if_pos (Finset.mem_Icc.mpr ⟨hn, h⟩)
  · rw [if_neg (fun mem => h (Finset.mem_Icc.mp mem).2),
      factorial_cast_zero (by omega : l ≤ n-1)]

theorem V_coeff {l n : ℕ} [Fact l.Prime] (hn : 0 < n) :
    (V l).coeff n = (2 : ZMod l)⁻¹ ^ (n-1) * (Nat.factorial (n-1) : ZMod l) := by
  rw [V, coeff_truncate]
  by_cases h : n ≤ l
  · exact if_pos (Finset.mem_Icc.mpr ⟨hn, h⟩)
  · rw [if_neg (fun mem => h (Finset.mem_Icc.mp mem).2),
      factorial_cast_zero (by omega : l ≤ n-1), mul_zero]

private theorem natDegree_truncate_le (l : ℕ) (c : ℕ → ZMod l) :
    (truncate l c).natDegree ≤ l := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro n hn
  rw [coeff_truncate, if_neg (fun mem => (not_le_of_gt hn) (Finset.mem_Icc.mp mem).2)]

theorem natDegree_A (l : ℕ) [Fact l.Prime] : (A l).natDegree = l := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (natDegree_truncate_le _ _)
  change (A l).coeff l ≠ 0
  have hl := (Fact.out : l.Prime).pos
  rw [A_coeff hl]
  exact factorial_cast_ne_zero (by omega)

private theorem two_ne_zero {l : ℕ} (hl : 2 < l) : (2 : ZMod l) ≠ 0 := by
  change ((2 : ℕ) : ZMod l) ≠ 0
  rw [ne_eq, ZMod.natCast_eq_zero_iff]
  exact fun div => (not_le_of_gt hl) (Nat.le_of_dvd (by decide) div)

private theorem top_power {l : ℕ} [Fact l.Prime] (hl : 2 < l) :
    (2 : ZMod l)⁻¹ ^ (l-1) = 1 :=
  ZMod.pow_card_sub_one_eq_one (inv_ne_zero (two_ne_zero hl))

private theorem previous_power {l : ℕ} [Fact l.Prime] (hl : 2 < l) :
    (2 : ZMod l)⁻¹ ^ (l-2) = 2 := by
  calc
    (2 : ZMod l)⁻¹ ^ (l-2) =
        (2 : ZMod l)⁻¹ ^ (l-2) * ((2 : ZMod l)⁻¹ * 2) := by
      rw [inv_mul_cancel₀ (two_ne_zero hl), mul_one]
    _ = 2 := by
      rw [← mul_assoc, ← pow_succ, show l-2+1 = l-1 by omega, top_power hl, one_mul]

theorem natDegree_V {l : ℕ} [Fact l.Prime] (hl : 2 < l) : (V l).natDegree = l := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (natDegree_truncate_le _ _)
  change (V l).coeff l ≠ 0
  rw [V_coeff (by omega : 0 < l), top_power hl, one_mul]
  exact factorial_cast_ne_zero (by omega)

theorem top_coefficient_difference {l : ℕ} [Fact l.Prime] (hl : 2 < l) :
    (V l - A l).coeff l = 0 := by
  rw [Polynomial.coeff_sub, V_coeff (by omega : 0 < l), A_coeff (by omega : 0 < l),
    top_power hl, one_mul, sub_self]

theorem previous_coefficient_difference {l : ℕ} [Fact l.Prime] (hl : 2 < l) :
    (V l - A l).coeff (l-1) = (Nat.factorial (l-2) : ZMod l) := by
  have hn : 0 < l-1 := by omega
  rw [Polynomial.coeff_sub, V_coeff hn, A_coeff hn,
    show l-1-1 = l-2 by omega, previous_power hl]
  ring

/-- The first cancellation is exactly one place, at the common top coefficient. -/
theorem natDegree_V_sub_A {l : ℕ} [Fact l.Prime] (hl : 2 < l) :
    (V l - A l).natDegree = l-1 := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rcases eq_or_ne n l with rfl | other
    · exact top_coefficient_difference hl
    have larger : l < n := by omega
    rw [Polynomial.coeff_sub,
      Polynomial.coeff_eq_zero_of_natDegree_lt ((natDegree_V hl).symm ▸ larger),
      Polynomial.coeff_eq_zero_of_natDegree_lt ((natDegree_A l).symm ▸ larger), sub_self]
  · rw [previous_coefficient_difference hl]
    exact factorial_cast_ne_zero (by omega)

/-- Evaluate the outer variable at V and its coefficient-polynomial variable at A. -/
noncomputable def evaluate (l : ℕ) (P : Polynomial (Polynomial (ZMod l))) :
    Polynomial (ZMod l) := P.eval₂ (Polynomial.compRingHom (A l)) (V l)

theorem no_relation {l : ℕ} [Fact l.Prime] (hl : 2 < l)
    {P : Polynomial (Polynomial (ZMod l))} (hP : P ≠ 0) (bound : P.natDegree < l) :
    evaluate l P ≠ 0 :=
  DegreeIndependence.no_relation_over_prime_field (natDegree_A l) (natDegree_V_sub_A hl) hP bound

/-- Bidegree at most d gives a degree bound of 2*d*l after substitution. -/
theorem natDegree_evaluate_le {l d : ℕ} [Fact l.Prime] (hl : 2 < l)
    {P : Polynomial (Polynomial (ZMod l))} (outer : P.natDegree ≤ d)
    (inner : ∀ j ∈ P.support, (P.coeff j).natDegree ≤ d) :
    (evaluate l P).natDegree ≤ 2*d*l := by
  rw [evaluate, Polynomial.eval₂_eq_sum, Polynomial.sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun j hj => ?_)
  rw [Polynomial.coe_compRingHom_apply]
  have hjd : j ≤ d := (Polynomial.le_natDegree_of_mem_supp j hj).trans outer
  calc
    ((P.coeff j).comp (A l) * V l ^ j).natDegree ≤
        ((P.coeff j).comp (A l)).natDegree + (V l ^ j).natDegree := Polynomial.natDegree_mul_le
    _ = (P.coeff j).natDegree*l + j*l := by
      rw [Polynomial.natDegree_comp, Polynomial.natDegree_pow, natDegree_A, natDegree_V hl]
    _ ≤ d*l + d*l := Nat.add_le_add (Nat.mul_le_mul_right l (inner j hj)) (Nat.mul_le_mul_right l hjd)
    _ = 2*d*l := by ring

/-- A nonzero modular coefficient occurs at or below the bidegree bound. -/
theorem exists_nonzero_coefficient {l d : ℕ} [Fact l.Prime] (hl : 2 < l) (hd : d < l)
    {P : Polynomial (Polynomial (ZMod l))} (hP : P ≠ 0) (outer : P.natDegree ≤ d)
    (inner : ∀ j ∈ P.support, (P.coeff j).natDegree ≤ d) :
    ∃ n ≤ 2*d*l, (evaluate l P).coeff n ≠ 0 := by
  have hn := no_relation hl hP (outer.trans_lt hd)
  refine ⟨(evaluate l P).natDegree, natDegree_evaluate_le hl outer inner, ?_⟩
  exact Polynomial.mem_support_iff.mp (Polynomial.natDegree_mem_support_of_nonzero hn)

/-- For a prime in the Bertrand range, the modular coefficient occurs
within the quadratic bound used for the factorial series. -/
theorem exists_nonzero_coefficient_quadratic {l d : ℕ} [Fact l.Prime]
    (hd : 2 ≤ d) (less : d < l) (upper : l ≤ 2*d)
    {P : Polynomial (Polynomial (ZMod l))} (hP : P ≠ 0) (outer : P.natDegree ≤ d)
    (inner : ∀ j ∈ P.support, (P.coeff j).natDegree ≤ d) :
    ∃ n ≤ 4*d^2, (evaluate l P).coeff n ≠ 0 := by
  obtain ⟨n, lim, hn⟩ := exists_nonzero_coefficient (lt_of_le_of_lt hd less) less hP outer inner
  have mul_bound := Nat.mul_le_mul_left (2*d) upper
  exact ⟨n, lim.trans (mul_bound.trans_eq (by ring)), hn⟩

#print axioms natDegree_A
#print axioms natDegree_V
#print axioms natDegree_V_sub_A
#print axioms no_relation
#print axioms exists_nonzero_coefficient
#print axioms exists_nonzero_coefficient_quadratic

end OMA.S_mo_212985.FactorialSeries
