import RestoNoUltimoPrimo
import PesosDeSelberg
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.ValMinAbs

namespace OMA.S_mo_212985.TerminalDeviations

open Progress TerminalRemainder TwoSquareTest

/-- Overshoot of the first triangular prefix reaching the prime sum. -/
noncomputable def triangularExcess (p : ℕ) : ℤ :=
  total (triangleEnd (primes (p : ℤ))) - primes (p : ℤ)

/-- Overshoot of the first nonprime prefix reaching the prime sum. -/
noncomputable def nonprimeExcess (p : ℕ) : ℤ :=
  others (endpoint (primes (p : ℤ))) - primes (p : ℤ)

noncomputable def lowerDenominator (p : ℕ) : ℕ :=
  endpoint (primes (p : ℤ)) + triangleEnd (primes (p : ℤ)) + 1

noncomputable def upperDenominator (p : ℕ) : ℕ :=
  triangleEnd (primes (p : ℤ)) + 1

/-- The least absolute residue of the excess difference divided by the lower denominator. -/
noncomputable def lowerDeviation (p : ℕ) : ℤ :=
  (((triangularExcess p - nonprimeExcess p : ℤ) : ZMod p) *
    (lowerDenominator p : ZMod p)⁻¹).valMinAbs

/-- The least absolute residue of the triangular excess divided by the upper denominator. -/
noncomputable def upperDeviation (p : ℕ) : ℤ :=
  (((triangularExcess p : ℤ) : ZMod p) * (upperDenominator p : ZMod p)⁻¹).valMinAbs

private theorem first_excess {f : ℕ → ℤ} {y : ℤ} (at_zero : f 0 < y)
    (reaches : ∃ n : ℕ, y ≤ f n) (step : ∀ n : ℕ, f (n + 1) ≤ f n + (n : ℤ) + 1) :
    0 ≤ f (Nat.find reaches) - y ∧ f (Nat.find reaches) - y < (Nat.find reaches : ℤ) := by
  have chosen : y ≤ f (Nat.find reaches) := Nat.find_spec reaches
  have positive : Nat.find reaches ≠ 0 := by
    intro zero
    rw [zero] at chosen
    omega
  obtain ⟨n, eq⟩ := Nat.exists_eq_succ_of_ne_zero positive
  have previous := Nat.find_min reaches (show n < Nat.find reaches by rw [eq]; omega)
  have increment := step n
  change f n.succ ≤ f n + (n : ℤ) + 1 at increment
  rw [eq] at chosen ⊢
  push_cast at chosen ⊢
  omega

private theorem next_total (n : ℕ) :
    total ((n + 1 : ℕ) : ℤ) = total (n : ℤ) + (n : ℤ) + 1 := by
  have next := twice_total (n + 1)
  push_cast at next ⊢
  nlinarith only [next, twice_total n]

private theorem next_nonprime (n : ℕ) :
    others ((n + 1 : ℕ) : ℤ) ≤ others (n : ℤ) + (n : ℤ) + 1 := by
  have prime_nonneg := (LargeFactorCut.prime_increment_bounds n).1
  linarith only [prime_nonneg, partition (n : ℤ), partition ((n + 1 : ℕ) : ℤ), next_total n]

private theorem cut_bounds {p : ℕ} (prime : p.Prime) :
    0 ≤ triangularExcess p ∧ triangularExcess p < (triangleEnd (primes (p : ℤ)) : ℤ) ∧
      0 ≤ nonprimeExcess p ∧ nonprimeExcess p < (endpoint (primes (p : ℤ)) : ℤ) ∧
      triangleEnd (primes (p : ℤ)) ≤ endpoint (primes (p : ℤ)) := by
  let y := primes (p : ℤ)
  have pos : 0 < y := (Nat.cast_pos.mpr prime.pos : (0 : ℤ) < p).trans_le (positive_prefix p prime)
  have zeroT : total (0 : ℤ) = 0 := by decide
  have zeroC : others (0 : ℤ) = 0 := by decide
  have boundsT : 0 ≤ total (triangleEnd y) - y ∧
      total (triangleEnd y) - y < (triangleEnd y : ℤ) := by
    unfold triangleEnd
    exact first_excess (f := fun n => total (n : ℤ)) (by change total (0 : ℤ) < y; omega)
      _ (fun n => (next_total n).le)
  have boundsC : 0 ≤ others (endpoint y) - y ∧
      others (endpoint y) - y < (endpoint y : ℤ) := by
    unfold endpoint
    exact first_excess (f := fun n => others (n : ℤ)) (by change others (0 : ℤ) < y; omega)
      _ next_nonprime
  have pNonneg : 0 ≤ primes (endpoint y : ℤ) := by
    unfold primes
    apply Finset.sum_nonneg
    intro n hn
    exact (by decide : (0 : ℤ) ≤ 2).trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
  have ordered : triangleEnd y ≤ endpoint y := by
    unfold triangleEnd
    exact Nat.find_min' _ (by linarith only [boundsC.1, pNonneg, partition (endpoint y : ℤ)])
  exact ⟨boundsT.1, boundsT.2, boundsC.1, boundsC.2, ordered⟩

private theorem signed_division_properties {p d : ℕ} (prime : p.Prime) (den : ¬ p ∣ d)
    (dpos : 0 < d) {a : ℤ} (small_d : |a| < (d : ℤ)) (small_p : |a| < (p : ℤ)) :
    let x := ((a : ZMod p) * (d : ZMod p)⁻¹).valMinAbs
    (x = 0 ↔ a = 0) ∧ (a ≠ 0 → (p : ℤ) - |a| ≤ (d : ℤ) * |x|) := by
  let _ : Fact p.Prime := ⟨prime⟩
  let x := ((a : ZMod p) * (d : ZMod p)⁻¹).valMinAbs
  change (x = 0 ↔ a = 0) ∧ (a ≠ 0 → (p : ℤ) - |a| ≤ (d : ℤ) * |x|)
  have d_ne : (d : ZMod p) ≠ 0 := fun zero => den ((ZMod.natCast_eq_zero_iff d p).mp zero)
  have congruence : (d : ZMod p) * (x : ZMod p) = (a : ZMod p) := by
    dsimp only [x]
    rw [ZMod.coe_valMinAbs, mul_left_comm, mul_inv_cancel₀ d_ne, mul_one]
  have divisible : (p : ℤ) ∣ (d : ℤ) * x - a := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    push_cast
    rw [congruence, sub_self]
  have dposZ : (0 : ℤ) < d := by exact_mod_cast dpos
  refine ⟨?_, ?_⟩
  · constructor
    · intro zero
      have div_a : (p : ℤ) ∣ a := by simpa [zero] using divisible
      exact Int.eq_zero_of_abs_lt_dvd div_a small_p
    · intro zero
      simp [x, zero, ZMod.valMinAbs_zero]
  · intro ne
    have ne_diff : (d : ℤ) * x - a ≠ 0 := by
      intro zero
      have same : (d : ℤ) * x = a := sub_eq_zero.mp zero
      have xne : x ≠ 0 := by
        intro xzero
        exact ne (by simpa [xzero] using same.symm)
      have size := mul_le_mul_of_nonneg_left (Int.one_le_abs xne) dposZ.le
      have measure : (d : ℤ) * |x| = |a| := by
        rw [← abs_of_pos dposZ, ← abs_mul, same]
      linarith only [size, measure, small_d]
    by_contra! small
    apply ne_diff (Int.eq_zero_of_abs_lt_dvd divisible ?_)
    calc
      |(d : ℤ) * x - a| ≤ |(d : ℤ) * x| + |a| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le ((d : ℤ) * x) (-a)
      _ = (d : ℤ) * |x| + |a| := by rw [abs_mul, abs_of_pos dposZ]
      _ < (p : ℤ) := by omega

/-- Each coordinate either vanishes or lies outside its excluded interval. -/
theorem prime_deviation_gaps (p : ℕ) (prime : p.Prime)
    (lower_unit : ¬ p ∣ lowerDenominator p) (upper_unit : ¬ p ∣ upperDenominator p)
    (cut_small : endpoint (primes (p : ℤ)) < p) :
    (lowerDeviation p = 0 ↔ triangularExcess p = nonprimeExcess p) ∧
    (upperDeviation p = 0 ↔ triangularExcess p = 0) ∧
    (triangularExcess p ≠ nonprimeExcess p →
      (p : ℤ) - (endpoint (primes (p : ℤ)) : ℤ) <
        (lowerDenominator p : ℤ) * |lowerDeviation p|) ∧
    (triangularExcess p ≠ 0 →
      (p : ℤ) - (triangleEnd (primes (p : ℤ)) : ℤ) <
        (upperDenominator p : ℤ) * |upperDeviation p|) := by
  let t := triangleEnd (primes (p : ℤ))
  let b := endpoint (primes (p : ℤ))
  let u := triangularExcess p
  let v := nonprimeExcess p
  obtain ⟨u_nonneg, u_lt, v_nonneg, v_lt, ordered⟩ := cut_bounds prime
  change 0 ≤ u at u_nonneg
  change u < (t : ℤ) at u_lt
  change 0 ≤ v at v_nonneg
  change v < (b : ℤ) at v_lt
  change t ≤ b at ordered
  change b < p at cut_small
  have ordZ : (t : ℤ) ≤ b := by exact_mod_cast ordered
  have b_lt_p : (b : ℤ) < p := by exact_mod_cast cut_small
  have abs_diff : |u - v| < (b : ℤ) := abs_lt.mpr (by constructor <;> omega)
  have abs_u : |u| < (t : ℤ) := by rwa [abs_of_nonneg u_nonneg]
  have d1_pos : 0 < lowerDenominator p := by unfold lowerDenominator; omega
  have d2_pos : 0 < upperDenominator p := by unfold upperDenominator; omega
  obtain ⟨lower_zero, lower_gap⟩ := signed_division_properties prime lower_unit d1_pos
    (a := u - v) (by unfold lowerDenominator; push_cast; change |u - v| < (b : ℤ) + t + 1; omega)
    (abs_diff.trans b_lt_p)
  obtain ⟨upper_zero, upper_gap⟩ := signed_division_properties prime upper_unit d2_pos
    (a := u) (by unfold upperDenominator; push_cast; change |u| < (t : ℤ) + 1; omega)
    (abs_u.trans (ordZ.trans_lt b_lt_p))
  change (lowerDeviation p = 0 ↔ u = v) ∧ (upperDeviation p = 0 ↔ u = 0) ∧
    (u ≠ v → (p : ℤ) - (b : ℤ) < (lowerDenominator p : ℤ) * |lowerDeviation p|) ∧
    (u ≠ 0 → (p : ℤ) - (t : ℤ) < (upperDenominator p : ℤ) * |upperDeviation p|)
  refine ⟨lower_zero.trans sub_eq_zero, upper_zero, ?_, ?_⟩
  · intro ne
    have gap : (p : ℤ) - |u - v| ≤ (lowerDenominator p : ℤ) * |lowerDeviation p| :=
      lower_gap (sub_ne_zero.mpr ne)
    omega
  · intro ne
    have gap : (p : ℤ) - |u| ≤ (upperDenominator p : ℤ) * |upperDeviation p| := upper_gap ne
    omega

/-- The real endpoints hit the prime sum exactly if both signed deviations lie
in the stated closed rectangle. In that case both deviations are zero. -/
theorem deviation_rectangle_iff_hits (p : ℕ) (prime : p.Prime)
    (lower_unit : ¬ p ∣ lowerDenominator p) (upper_unit : ¬ p ∣ upperDenominator p)
    (cut_small : endpoint (primes (p : ℤ)) < p) :
    ((lowerDenominator p : ℤ) * |lowerDeviation p| ≤ (p : ℤ) - (endpoint (primes (p : ℤ)) : ℤ) ∧
     (upperDenominator p : ℤ) * |upperDeviation p| ≤ (p : ℤ) - (triangleEnd (primes (p : ℤ)) : ℤ)) ↔
    total (triangleEnd (primes (p : ℤ))) = primes (p : ℤ) ∧
      others (endpoint (primes (p : ℤ))) = primes (p : ℤ) := by
  obtain ⟨lower_zero, upper_zero, lower_gap, upper_gap⟩ :=
    prime_deviation_gaps p prime lower_unit upper_unit cut_small
  constructor
  · rintro ⟨rx, rz⟩
    have hu : triangularExcess p = 0 := by
      by_contra ne
      exact (not_lt_of_ge rz) (upper_gap ne)
    have huv : triangularExcess p = nonprimeExcess p := by
      by_contra ne
      exact (not_lt_of_ge rx) (lower_gap ne)
    exact ⟨sub_eq_zero.mp hu, sub_eq_zero.mp (huv.symm.trans hu)⟩
  · rintro ⟨left_hit, right_hit⟩
    have hu : triangularExcess p = 0 := sub_eq_zero.mpr left_hit
    have hv : nonprimeExcess p = 0 := sub_eq_zero.mpr right_hit
    have x_zero := lower_zero.mpr (hu.trans hv.symm)
    have z_zero := upper_zero.mpr hu
    obtain ⟨_, _, _, _, ordered⟩ := cut_bounds prime
    have t_le : triangleEnd (primes (p : ℤ)) ≤ p := ordered.trans cut_small.le
    have b_leZ : (endpoint (primes (p : ℤ)) : ℤ) ≤ p := by exact_mod_cast cut_small.le
    have t_leZ : (triangleEnd (primes (p : ℤ)) : ℤ) ≤ p := by exact_mod_cast t_le
    simpa [x_zero, z_zero] using And.intro (sub_nonneg.mpr b_leZ) (sub_nonneg.mpr t_leZ)

/-- The verified prime-sum bounds ensure all the size and unit conditions
of the rectangle theorem at every prime from two to the power twenty-three. -/
theorem deviation_conditions_of_large_index (p : ℕ) (large : 2 ^ 23 ≤ p) :
    (¬ p ∣ lowerDenominator p) ∧ (¬ p ∣ upperDenominator p) ∧
      endpoint (primes (p : ℤ)) < p := by
  let a := (p + 2) / 3
  let b := (2 * p + 4) / 5
  have lower : 8388608 ≤ p := by simpa using large
  have a_size : p ≤ 3 * a := by dsimp [a]; omega
  have b_size : 2 * p ≤ 5 * b := by dsimp [b]; omega
  have wheel_size : 1000 ≤ b := by dsimp [b]; omega
  have a_sizeZ : (p : ℤ) ≤ 3 * (a : ℤ) := by exact_mod_cast a_size
  have b_sizeZ : 2 * (p : ℤ) ≤ 5 * (b : ℤ) := by exact_mod_cast b_size
  have squareA := mul_le_mul a_sizeZ a_sizeZ (Int.natCast_nonneg p)
    (show (0 : ℤ) ≤ 3 * (a : ℤ) by positivity)
  have squareB := mul_le_mul b_sizeZ b_sizeZ
    (show (0 : ℤ) ≤ 2 * (p : ℤ) by positivity) (show (0 : ℤ) ≤ 5 * (b : ℤ) by positivity)
  have prime_bound := TerminalBound.prime_sum_bound_two_pow_23 p large
  have wheel_bound := TerminalBound.wheel_bound_1000 b wheel_size
  have atA : primes (p : ℤ) ≤ total (a : ℤ) := by
    nlinarith only [prime_bound, twice_total a, squareA, Int.natCast_nonneg a]
  have atB : primes (p : ℤ) ≤ others (b : ℤ) := by
    nlinarith only [prime_bound, wheel_bound, twice_total b, partition (b : ℤ),
      squareB, sq_nonneg (p : ℤ), Int.natCast_nonneg b]
  have small : a + b ≤ p - 2 := by dsimp [a, b]; omega
  have span := sum_endpoints_of_caps atA atB small
  have J_small : lowerDenominator p < p := by unfold lowerDenominator; omega
  have E_small : upperDenominator p < p := by unfold lowerDenominator at J_small; unfold upperDenominator; omega
  have J_pos : 0 < lowerDenominator p := by unfold lowerDenominator; omega
  have E_pos : 0 < upperDenominator p := by unfold upperDenominator; omega
  exact ⟨fun divides => (not_le_of_gt J_small) (Nat.le_of_dvd J_pos divides),
    fun divides => (not_le_of_gt E_small) (Nat.le_of_dvd E_pos divides), by omega⟩

private theorem half_offset {K : Type*} [Field K] {a d h value : K}
    (two_ne : (2 : K) ≠ 0) (d_ne : d ≠ 0)
    (identity : 2 * a = 2 * value - h * d) :
    a * d⁻¹ = value * d⁻¹ - h * (2 : K)⁻¹ := by
  apply mul_left_cancel₀ (mul_ne_zero two_ne d_ne)
  calc
    (2 * d) * (a * d⁻¹) = 2 * a * (d * d⁻¹) := by ring
    _ = 2 * a := by rw [mul_inv_cancel₀ d_ne, mul_one]
    _ = 2 * value - h * d := identity
    _ = 2 * value * (d * d⁻¹) - h * d * (2 * (2 : K)⁻¹) := by
      rw [mul_inv_cancel₀ d_ne, mul_inv_cancel₀ two_ne, mul_one, mul_one]
    _ = (2 * d) * (value * d⁻¹ - h * (2 : K)⁻¹) := by ring

/-- For an odd prime, the excess definitions give the offsets from the two
factor ratios with numerators b−t and p−t, reduced in the prime field. -/
theorem deviations_eq_ratio_residues (p : ℕ) (prime : p.Prime) (odd : p ≠ 2)
    (lower_unit : ¬ p ∣ lowerDenominator p) (upper_unit : ¬ p ∣ upperDenominator p) :
    let t := triangleEnd (primes (p : ℤ))
    let b := endpoint (primes (p : ℤ))
    lowerDeviation p = ((primes (b : ℤ) : ZMod p) * (lowerDenominator p : ZMod p)⁻¹ -
      ((b : ZMod p) - (t : ZMod p)) * (2 : ZMod p)⁻¹).valMinAbs ∧
    upperDeviation p = (-(primes (p : ℤ) : ZMod p) * ((p + t + 1 : ℕ) : ZMod p)⁻¹ -
      ((p : ZMod p) - (t : ZMod p)) * (2 : ZMod p)⁻¹).valMinAbs := by
  intro t b
  let _ : Fact p.Prime := ⟨prime⟩
  let y := primes (p : ℤ)
  have two_ne : (2 : ZMod p) ≠ 0 := by
    intro zero
    have divides : p ∣ (2 : ℕ) := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using zero)
    exact odd (le_antisymm (Nat.le_of_dvd (by decide) divides) prime.two_le)
  have J_ne : (lowerDenominator p : ZMod p) ≠ 0 :=
    fun zero => lower_unit ((ZMod.natCast_eq_zero_iff _ p).mp zero)
  have E_eq : ((p + t + 1 : ℕ) : ZMod p) = (upperDenominator p : ZMod p) := by
    change ((p + t + 1 : ℕ) : ZMod p) = ((t + 1 : ℕ) : ZMod p)
    simp only [Nat.cast_add, Nat.cast_one, ZMod.natCast_self, zero_add]
  have E_ne : ((p + t + 1 : ℕ) : ZMod p) ≠ 0 := by
    rw [E_eq]
    exact fun zero => upper_unit ((ZMod.natCast_eq_zero_iff _ p).mp zero)
  have lower_int : 2 * (triangularExcess p - nonprimeExcess p) =
      2 * primes (b : ℤ) - ((b : ℤ) - (t : ℤ)) * (lowerDenominator p : ℤ) := by
    change 2 * (total (t : ℤ) - y - (others (b : ℤ) - y)) = _
    have denom : (lowerDenominator p : ℤ) = (b : ℤ) + (t : ℤ) + 1 := by
      change ((b + t + 1 : ℕ) : ℤ) = _
      push_cast
      rfl
    rw [denom]
    nlinarith only [twice_total t, twice_total b, partition (b : ℤ)]
  have lower_field : (2 : ZMod p) * ((triangularExcess p - nonprimeExcess p : ℤ) : ZMod p) =
      2 * (primes (b : ℤ) : ZMod p) -
        ((b : ZMod p) - (t : ZMod p)) * (lowerDenominator p : ZMod p) := by
    have cast := congrArg (fun q : ℤ => (q : ZMod p)) lower_int
    push_cast at cast ⊢
    exact cast
  have upper_int : 2 * triangularExcess p =
      (t : ℤ) * ((t : ℤ) + 1) - 2 * y := by
    change 2 * (total (t : ℤ) - y) = _
    linarith only [twice_total t]
  have upper_field : (2 : ZMod p) * (triangularExcess p : ZMod p) =
      2 * (-(y : ZMod p)) -
        ((p : ZMod p) - (t : ZMod p)) * ((p + t + 1 : ℕ) : ZMod p) := by
    have cast := congrArg (fun q : ℤ => (q : ZMod p)) upper_int
    push_cast at cast ⊢
    rw [cast, ZMod.natCast_self]
    ring
  unfold lowerDeviation upperDeviation
  refine ⟨congrArg ZMod.valMinAbs (half_offset two_ne J_ne lower_field), ?_⟩
  rw [← E_eq]
  exact congrArg ZMod.valMinAbs (half_offset two_ne E_ne upper_field)

end OMA.S_mo_212985.TerminalDeviations

#print axioms OMA.S_mo_212985.TerminalDeviations.prime_deviation_gaps
#print axioms OMA.S_mo_212985.TerminalDeviations.deviation_rectangle_iff_hits
#print axioms OMA.S_mo_212985.TerminalDeviations.deviation_conditions_of_large_index
#print axioms OMA.S_mo_212985.TerminalDeviations.deviations_eq_ratio_residues
