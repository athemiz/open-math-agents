import DistanciasEmAcertosColineares
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Int.Basic

namespace OMA.S_mo_212985.CollinearMeans

private theorem triangle_determinant_product
    {J x₁ x₂ tStar t₁ M D : ℝ}
    (identity : J ^ 2 * (twiceTriangle tStar - twiceTriangle t₁) =
      x₁ * x₂ * (M - D)) :
    (J * (tStar - t₁)) * (J * (tStar + t₁ + 1)) = x₁ * x₂ * (M - D) := by
  calc
    _ = J ^ 2 * (twiceTriangle tStar - twiceTriangle t₁) := by
      unfold twiceTriangle
      ring
    _ = _ := identity

private theorem abs_sub_le_endpoint_max {lo hi M D : ℝ}
    (lower : lo ≤ M) (upper : M ≤ hi) :
    |M - D| ≤ max |lo - D| |hi - D| := by
  refine abs_le.2 ⟨?_, ?_⟩
  · calc
      -max |lo - D| |hi - D| ≤ -|lo - D| :=
        neg_le_neg (le_max_left _ _)
      _ ≤ lo - D := neg_abs_le _
      _ ≤ M - D := sub_le_sub_right lower D
  · calc
      M - D ≤ hi - D := sub_le_sub_right upper D
      _ ≤ |hi - D| := le_abs_self _
      _ ≤ max |lo - D| |hi - D| := le_max_right _ _

/-- Keep the interval containing M explicit so the lower bounds from the
two oriented pairs of edges can refine the determinant test. -/
theorem lower_index_determinant_scaled_bound
    {J x₁ x₂ t₀ tStar t₁ M D lo hi : ℝ}
    (total : J = x₁ + x₂) (positive : 0 < J)
    (step₁ : 0 ≤ x₁) (step₂ : 0 ≤ x₂)
    (base : 0 ≤ t₀) (chord : t₀ ≤ tStar) (middle : t₀ ≤ t₁)
    (lower : lo ≤ M) (upper : M ≤ hi)
    (identity : J ^ 2 * (twiceTriangle tStar - twiceTriangle t₁) =
      x₁ * x₂ * (M - D)) :
    4 * (2 * t₀ + 1) * |J * (tStar - t₁)| ≤ J * max |lo - D| |hi - D| := by
  have denominator : 0 < tStar + t₁ + 1 := by linarith only [base, chord, middle]
  have gap : 2 * t₀ + 1 ≤ tStar + t₁ + 1 := by linarith only [chord, middle]
  have product_nonneg : 0 ≤ x₁ * x₂ := mul_nonneg step₁ step₂
  have balanced : 4 * (x₁ * x₂) ≤ J ^ 2 := by
    rw [total]
    nlinarith only [sq_nonneg (x₁ - x₂)]
  have abs_product :
      |J * (tStar - t₁)| * (J * (tStar + t₁ + 1)) =
        x₁ * x₂ * |M - D| := by
    calc
      _ = |(J * (tStar - t₁)) * (J * (tStar + t₁ + 1))| := by
        rw [abs_mul (J * (tStar - t₁)) (J * (tStar + t₁ + 1)),
          abs_of_nonneg (mul_nonneg positive.le denominator.le)]
      _ = |(x₁ * x₂) * (M - D)| := congrArg abs
        (triangle_determinant_product identity)
      _ = _ := by rw [abs_mul, abs_of_nonneg product_nonneg]
  apply (mul_le_mul_iff_right₀ positive).mp
  calc
    J * (4 * (2 * t₀ + 1) * |J * (tStar - t₁)|) =
        4 * (|J * (tStar - t₁)| * (J * (2 * t₀ + 1))) := by ring
    _ ≤ 4 * (|J * (tStar - t₁)| * (J * (tStar + t₁ + 1))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left gap positive.le) (abs_nonneg _)) (by norm_num)
    _ = (4 * (x₁ * x₂)) * |M - D| := by rw [abs_product]; ring
    _ ≤ (4 * (x₁ * x₂)) * max |lo - D| |hi - D| :=
        mul_le_mul_of_nonneg_left (abs_sub_le_endpoint_max lower upper)
          (mul_nonneg (by norm_num) product_nonneg)
    _ ≤ J ^ 2 * max |lo - D| |hi - D| :=
        mul_le_mul_of_nonneg_right balanced
          ((abs_nonneg (lo - D)).trans (le_max_left _ _))
    _ = J * (J * max |lo - D| |hi - D|) := by ring

/-- The bound in the usual form with M between zero and 2JQ. -/
theorem lower_index_determinant_abs_bound
    {J x₁ x₂ t₀ tStar t₁ M D Q : ℝ}
    (total : J = x₁ + x₂) (positive : 0 < J)
    (step₁ : 0 ≤ x₁) (step₂ : 0 ≤ x₂)
    (base : 0 ≤ t₀) (chord : t₀ ≤ tStar) (middle : t₀ ≤ t₁)
    (lower : 0 ≤ M) (upper : M ≤ 2 * J * Q)
    (identity : J ^ 2 * (twiceTriangle tStar - twiceTriangle t₁) =
      x₁ * x₂ * (M - D)) :
    |J * (tStar - t₁)| ≤ J * max |D| |2 * J * Q - D| / (4 * (2 * t₀ + 1)) := by
  have factor : 0 < 4 * (2 * t₀ + 1) := by linarith only [base]
  apply (le_div_iff₀ factor).2
  simpa only [zero_sub, abs_neg, mul_comm |J * (tStar - t₁)|] using
    lower_index_determinant_scaled_bound total positive step₁ step₂ base chord middle
      lower upper identity

/-- The signed determinant has the sign of the lower interpolation defect. -/
theorem lower_index_determinant_sign
    {J x₁ x₂ t₀ tStar t₁ M D : ℝ}
    (positive : 0 < J) (step₁ : 0 < x₁) (step₂ : 0 < x₂)
    (base : 0 ≤ t₀) (chord : t₀ ≤ tStar) (middle : t₀ ≤ t₁)
    (identity : J ^ 2 * (twiceTriangle tStar - twiceTriangle t₁) =
      x₁ * x₂ * (M - D)) :
    (0 < J * (tStar - t₁) ↔ D < M) ∧
    (J * (tStar - t₁) < 0 ↔ M < D) := by
  have denominator : 0 < J * (tStar + t₁ + 1) :=
    mul_pos positive (by linarith only [base, chord, middle])
  have product := triangle_determinant_product identity
  have scale : 0 < x₁ * x₂ := mul_pos step₁ step₂
  constructor
  · rw [← mul_pos_iff_of_pos_right denominator, product, mul_pos_iff_of_pos_left scale,
      sub_pos]
  · constructor
    · intro negative
      have hit : (x₁ * x₂) * (M - D) < 0 :=
        product ▸ mul_neg_of_neg_of_pos negative denominator
      by_contra! false
      exact (not_lt_of_ge (mul_nonneg scale.le (sub_nonneg.mpr false))) hit
    · intro negative
      have hit : (J * (tStar - t₁)) * (J * (tStar + t₁ + 1)) < 0 :=
        product.symm ▸ mul_neg_of_pos_of_neg scale (sub_neg.mpr negative)
      by_contra! false
      exact (not_lt_of_ge (mul_nonneg false denominator.le)) hit

private theorem cast_le_abs_of_dvd {h d : ℤ} (nonzero : h ≠ 0) (divides : d ∣ h) :
    (d : ℝ) ≤ |(h : ℝ)| := by
  have result : d ≤ |h| := Int.le_of_dvd (abs_pos.mpr nonzero) ((dvd_abs d h).mpr divides)
  exact_mod_cast result

/-- The determinant clears the interpolation denominator. -/
theorem lower_index_determinant_cast
    {J x₁ t₀ t₁ t₂ : ℤ} {tStar : ℝ}
    (interpolation : (J : ℝ) * (tStar - t₀) = (x₁ : ℝ) * ((t₂ : ℝ) - t₀)) :
    ((x₁ * (t₂ - t₀) - J * (t₁ - t₀) : ℤ) : ℝ) = (J : ℝ) * (tStar - t₁) := by
  simp only [Int.cast_sub, Int.cast_mul]
  rw [← interpolation]
  ring

theorem lower_index_determinant_dvd
    {d J x₁ t₀ t₁ t₂ : ℤ} (divides_steps : d ∣ J) (divides_index : d ∣ t₂ - t₀) :
    d ∣ x₁ * (t₂ - t₀) - J * (t₁ - t₀) :=
  dvd_sub (dvd_mul_of_dvd_right divides_index _) (dvd_mul_of_dvd_left divides_steps _)

/-- If the interpolation bound is smaller than the divisor of the integral
determinant, the middle index lies exactly on the chord. -/
theorem lower_index_collinear_of_test
    {h d : ℤ} {J x₁ x₂ t₀ tStar t₁ M D lo hi : ℝ}
    (total : J = x₁ + x₂) (positive : 0 < J)
    (step₁ : 0 ≤ x₁) (step₂ : 0 ≤ x₂)
    (base : 0 ≤ t₀) (chord : t₀ ≤ tStar) (middle : t₀ ≤ t₁)
    (lower : lo ≤ M) (upper : M ≤ hi)
    (identity : J ^ 2 * (twiceTriangle tStar - twiceTriangle t₁) =
      x₁ * x₂ * (M - D))
    (cast_eq : (h : ℝ) = J * (tStar - t₁)) (divides : d ∣ h)
    (test : J * max |lo - D| |hi - D| < 4 * (d : ℝ) * (2 * t₀ + 1)) :
    h = 0 ∧ tStar = t₁ := by
  have factor : 0 ≤ 4 * (2 * t₀ + 1) := by positivity
  have scaled := lower_index_determinant_scaled_bound total positive step₁ step₂
    base chord middle lower upper identity
  have zero : h = 0 := by
    by_contra nonzero
    have comparison : 4 * (2 * t₀ + 1) * (d : ℝ) ≤
        4 * (2 * t₀ + 1) * |J * (tStar - t₁)| := by
      rw [← cast_eq]
      exact mul_le_mul_of_nonneg_left (cast_le_abs_of_dvd nonzero divides) factor
    have test' : J * max |lo - D| |hi - D| < 4 * (2 * t₀ + 1) * (d : ℝ) := by
      convert test using 1
      ring
    exact (not_lt_of_ge (comparison.trans scaled)) test'
  have product_zero : J * (tStar - t₁) = 0 := by
    rw [← cast_eq, zero, Int.cast_zero]
  exact ⟨zero, sub_eq_zero.mp ((mul_eq_zero.mp product_zero).resolve_left positive.ne')⟩

/-- If D exceeds 2JQ, the determinant is negative and is a nonzero multiple
of d, giving the lower bound on JD. -/
theorem lower_index_determinant_large_D
    {h d : ℤ} {J x₁ x₂ t₀ tStar t₁ M D Q : ℝ}
    (total : J = x₁ + x₂) (positive : 0 < J)
    (step₁ : 0 < x₁) (step₂ : 0 < x₂)
    (base : 0 ≤ t₀) (chord : t₀ ≤ tStar) (middle : t₀ ≤ t₁)
    (lower : 0 ≤ M) (upper : M ≤ 2 * J * Q)
    (identity : J ^ 2 * (twiceTriangle tStar - twiceTriangle t₁) =
      x₁ * x₂ * (M - D))
    (cast_eq : (h : ℝ) = J * (tStar - t₁)) (divides : d ∣ h)
    (large : 2 * J * Q < D) :
    h < 0 ∧ 4 * (d : ℝ) * (2 * t₀ + 1) ≤ J * D := by
  have det_negative := (lower_index_determinant_sign positive step₁ step₂
    base chord middle identity).2.mpr (upper.trans_lt large)
  have negative : h < 0 := by
    rw [← cast_eq] at det_negative
    exact_mod_cast det_negative
  have upper_nonneg := lower.trans upper
  have abs_max : max |(0 : ℝ) - D| |2 * J * Q - D| = D := by
    rw [zero_sub, abs_neg, abs_of_pos (upper_nonneg.trans_lt large),
      abs_of_neg (sub_neg.mpr large)]
    exact max_eq_left (by linarith only [upper_nonneg])
  refine ⟨negative, ?_⟩
  calc
    4 * (d : ℝ) * (2 * t₀ + 1) = 4 * (2 * t₀ + 1) * (d : ℝ) := by ring
    _ ≤ 4 * (2 * t₀ + 1) * |J * (tStar - t₁)| := by
      rw [← cast_eq]
      exact mul_le_mul_of_nonneg_left (cast_le_abs_of_dvd negative.ne divides) (by positivity)
    _ ≤ J * max |(0 : ℝ) - D| |2 * J * Q - D| :=
      lower_index_determinant_scaled_bound total positive step₁.le step₂.le base chord middle
        lower upper identity
    _ = J * D := by rw [abs_max]

/-- Specialize the existing interpolation identity to three exact cuts,
given the weighted edge expression with its denominator cleared. -/
theorem exact_lower_edges_determinant_identity {P C : ℝ → ℝ}
    {B₀ B₁ B₂ t₀ t₁ t₂ tStar x₁ x₂ J q₁ q₂ L₁ R₂ M : ℝ}
    (total : J = x₁ + x₂)
    (interpolation : J * (tStar - t₀) = x₁ * (t₂ - t₀))
    (lower₁ : B₁ = B₀ + x₁ + q₁) (lower₂ : B₂ = B₁ + x₂ + q₂)
    (cut₀ : 2 * C B₀ = twiceTriangle B₀ - 2 * P B₀)
    (cut₁ : 2 * C B₁ = twiceTriangle B₁ - 2 * P B₁)
    (cut₂ : 2 * C B₂ = twiceTriangle B₂ - 2 * P B₂)
    (hit₀ : twiceTriangle t₀ = 2 * C B₀)
    (hit₁ : twiceTriangle t₁ = 2 * C B₁)
    (hit₂ : twiceTriangle t₂ = 2 * C B₂)
    (left : L₁ = P B₁ - P B₀ - q₁ * B₀)
    (right : R₂ = q₂ * B₂ - (P B₂ - P B₁))
    (weighted : x₁ * x₂ * M =
      J * x₂ * (2 * L₁ - q₁ * (q₁ + 1)) + J * x₁ * (2 * R₂ - q₂ * (q₂ - 1))) :
    J ^ 2 * (twiceTriangle tStar - twiceTriangle t₁) =
      x₁ * x₂ * (M - ((t₂ - t₀) ^ 2 - J ^ 2)) := by
  have identity := lower_edges_interpolation (e₀ := 0) (e₂ := 0) total interpolation
    lower₁ lower₂ cut₀ cut₁ cut₂ (by linarith only [hit₀]) (by linarith only [hit₂]) left right
  rw [← hit₁, ← weighted] at identity
  simpa only [mul_zero, add_zero, sub_zero, mul_sub] using identity

#print axioms lower_index_determinant_abs_bound
#print axioms lower_index_determinant_sign
#print axioms lower_index_collinear_of_test
#print axioms lower_index_determinant_large_D
#print axioms exact_lower_edges_determinant_identity

end OMA.S_mo_212985.CollinearMeans
