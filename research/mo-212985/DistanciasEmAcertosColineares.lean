import MediasEmAcertosColineares
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

namespace OMA.S_mo_212985.CollinearMeans

/-- This polynomial identity uses only sums of edge distances, so either
prime count may vanish. Multiplication by `K₁ * K₂` clears the denominators. -/
theorem lower_edges_identity {P : ℝ → ℝ}
    {B₀ B₁ B₂ t₀ t₁ t₂ A J K₁ K₂ d₁ d₂ q₁ q₂ L₁ R₂ : ℝ}
    (lower₁ : B₁ = B₀ + (J + d₁) * K₁)
    (lower₂ : B₂ = B₁ + (J + d₂) * K₂)
    (triangular₁ : t₁ = t₀ + A * K₁) (triangular₂ : t₂ = t₁ + A * K₂)
    (count₁ : q₁ = K₁ * d₁) (count₂ : q₂ = K₂ * d₂)
    (gap₁ : 2 * (P B₁ - P B₀) =
      twiceTriangle B₁ - twiceTriangle B₀ - twiceTriangle t₁ + twiceTriangle t₀)
    (gap₂ : 2 * (P B₂ - P B₁) =
      twiceTriangle B₂ - twiceTriangle B₁ - twiceTriangle t₂ + twiceTriangle t₁)
    (left : L₁ = P B₁ - P B₀ - q₁ * B₀)
    (right : R₂ = q₂ * B₂ - (P B₂ - P B₁)) :
    2 * (K₂ * L₁ + K₁ * R₂) = K₁ * K₂ *
      ((K₁ + K₂) * (A ^ 2 - J ^ 2) + K₁ * d₁ ^ 2 + K₂ * d₂ ^ 2 + d₁ - d₂) := by
  subst L₁ R₂ q₁ q₂ B₂ t₂ B₁ t₁
  unfold twiceTriangle at gap₁ gap₂
  linear_combination K₂ * gap₁ - K₁ * gap₂

/-- Normalizing by the positive step lengths recovers the two edge offsets. -/
theorem lower_edges_normalized {A J K₁ K₂ d₁ d₂ L₁ R₂ : ℝ}
    (step₁ : 0 < K₁) (step₂ : 0 < K₂)
    (identity : 2 * (K₂ * L₁ + K₁ * R₂) = K₁ * K₂ *
      ((K₁ + K₂) * (A ^ 2 - J ^ 2) + K₁ * d₁ ^ 2 + K₂ * d₂ ^ 2 + d₁ - d₂)) :
    2 * (L₁ / K₁ + R₂ / K₂) =
      (K₁ + K₂) * (A ^ 2 - J ^ 2) + K₁ * d₁ ^ 2 + K₂ * d₂ ^ 2 + d₁ - d₂ := by
  apply mul_left_cancel₀ (mul_ne_zero (ne_of_gt step₁) (ne_of_gt step₂))
  calc
    K₁ * K₂ * (2 * (L₁ / K₁ + R₂ / K₂)) = 2 * (K₂ * L₁ + K₁ * R₂) := by
      field_simp [ne_of_gt step₁, ne_of_gt step₂]
    _ = _ := identity

/-- The hypothesis on each edge follows from the spacing of distinct odd
primes and the strict distance of the adjacent prime from the endpoint. -/
theorem lower_edges_spacing_bound {A J K₁ K₂ d₁ d₂ q₁ q₂ L₁ R₂ : ℝ}
    (step₁ : 0 < K₁) (step₂ : 0 < K₂)
    (count₁ : q₁ = K₁ * d₁) (count₂ : q₂ = K₂ * d₂)
    (left : q₁ ^ 2 ≤ L₁) (right : q₂ ^ 2 ≤ R₂)
    (identity : 2 * (K₂ * L₁ + K₁ * R₂) = K₁ * K₂ *
      ((K₁ + K₂) * (A ^ 2 - J ^ 2) + K₁ * d₁ ^ 2 + K₂ * d₂ ^ 2 + d₁ - d₂)) :
    K₁ * d₁ ^ 2 + K₂ * d₂ ^ 2 ≤ (K₁ + K₂) * (A ^ 2 - J ^ 2) + d₁ - d₂ := by
  have left' : K₁ * d₁ ^ 2 ≤ L₁ / K₁ := by
    apply (le_div_iff₀ step₁).2
    calc
      K₁ * d₁ ^ 2 * K₁ = q₁ ^ 2 := by rw [count₁]; ring
      _ ≤ L₁ := left
  have right' : K₂ * d₂ ^ 2 ≤ R₂ / K₂ := by
    apply (le_div_iff₀ step₂).2
    calc
      K₂ * d₂ ^ 2 * K₂ = q₂ ^ 2 := by rw [count₂]; ring
      _ ≤ R₂ := right
  linarith only [left', right', lower_edges_normalized step₁ step₂ identity]

/-- Interpolation of the triangular index, with arbitrary residuals at the
outer cuts. The scalar multiplying the residual at the middle cut is `J ^ 2`.
Written with cleared denominators, the equality is polynomial. -/
theorem lower_edges_interpolation {P C : ℝ → ℝ}
    {B₀ B₁ B₂ t₀ t₂ tStar x₁ x₂ J q₁ q₂ L₁ R₂ e₀ e₂ : ℝ}
    (total : J = x₁ + x₂)
    (interpolation : J * (tStar - t₀) = x₁ * (t₂ - t₀))
    (lower₁ : B₁ = B₀ + x₁ + q₁) (lower₂ : B₂ = B₁ + x₂ + q₂)
    (cut₀ : 2 * C B₀ = twiceTriangle B₀ - 2 * P B₀)
    (cut₁ : 2 * C B₁ = twiceTriangle B₁ - 2 * P B₁)
    (cut₂ : 2 * C B₂ = twiceTriangle B₂ - 2 * P B₂)
    (error₀ : 2 * e₀ = twiceTriangle t₀ - 2 * C B₀)
    (error₂ : 2 * e₂ = twiceTriangle t₂ - 2 * C B₂)
    (left : L₁ = P B₁ - P B₀ - q₁ * B₀)
    (right : R₂ = q₂ * B₂ - (P B₂ - P B₁)) :
    J ^ 2 * (twiceTriangle tStar - 2 * C B₁) - 2 * J * (x₂ * e₀ + x₁ * e₂) =
      J * x₂ * (2 * L₁ - q₁ * (q₁ + 1)) + J * x₁ * (2 * R₂ - q₂ * (q₂ - 1)) -
        x₁ * x₂ * ((t₂ - t₀) ^ 2 - J ^ 2) := by
  subst L₁ R₂ B₂ B₁ J
  unfold twiceTriangle at cut₀ cut₁ cut₂ error₀ error₂ ⊢
  linear_combination
    ((x₁ + x₂) * (tStar + t₀ + 1) + x₁ * (t₂ - t₀)) * interpolation -
      (x₁ + x₂) * x₂ * error₀ - (x₁ + x₂) * x₁ * error₂ +
      (x₁ + x₂) * x₂ * cut₀ - (x₁ + x₂) ^ 2 * cut₁ + (x₁ + x₂) * x₁ * cut₂

/-- Expressing the two offsets from the central cut complements the
outer offsets. The sum here is multiplied by `x₁ * x₂`. -/
theorem lower_edges_complement {P : ℝ → ℝ}
    {B₀ B₁ B₂ x₁ x₂ J q₁ q₂ L₁ R₁ L₂ R₂ : ℝ}
    (lower₁ : B₁ = B₀ + x₁ + q₁) (lower₂ : B₂ = B₁ + x₂ + q₂)
    (left₁ : L₁ = P B₁ - P B₀ - q₁ * B₀)
    (right₁ : R₁ = q₁ * B₁ - (P B₁ - P B₀))
    (left₂ : L₂ = P B₂ - P B₁ - q₂ * B₁)
    (right₂ : R₂ = q₂ * B₂ - (P B₂ - P B₁)) :
    (J * x₂ * (2 * L₁ - q₁ * (q₁ + 1)) + J * x₁ * (2 * R₂ - q₂ * (q₂ - 1))) +
      (J * x₂ * (2 * R₁ - q₁ * (q₁ - 1)) + J * x₁ * (2 * L₂ - q₂ * (q₂ + 1))) =
      2 * J * x₁ * x₂ * (q₁ + q₂) := by
  subst L₁ R₁ L₂ R₂ B₂ B₁
  ring

#print axioms lower_edges_identity
#print axioms lower_edges_normalized
#print axioms lower_edges_spacing_bound
#print axioms lower_edges_interpolation
#print axioms lower_edges_complement

end OMA.S_mo_212985.CollinearMeans
