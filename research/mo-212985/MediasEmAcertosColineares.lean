import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OMA.S_mo_212985.CollinearMeans

/-- Twice the triangular polynomial, so the mean hypotheses require no division. -/
def twiceTriangle (x : ℝ) : ℝ := x * (x + 1)

private theorem twice_mean_formula {B t h a q μ : ℝ} (hq : q ≠ 0)
    (mean : q * (2 * μ) =
      twiceTriangle (B + h * q) - twiceTriangle B -
        twiceTriangle (t + a * q) + twiceTriangle t) :
    2 * μ = 2 * h * B - 2 * a * t + h - a + (h ^ 2 - a ^ 2) * q := by
  apply mul_left_cancel₀ hq
  calc
    q * (2 * μ) = twiceTriangle (B + h * q) - twiceTriangle B -
        twiceTriangle (t + a * q) + twiceTriangle t := mean
    _ = q * (2 * h * B - 2 * a * t + h - a + (h ^ 2 - a ^ 2) * q) := by
      unfold twiceTriangle
      ring

/-- With a common direction for both gaps, the two edge offsets of the
lower prime means determine the indicated quadratic expression in the slopes. -/
theorem lower_means_edge_identity {B₀ B₁ B₂ t₀ t₁ t₂ h a q₁ q₂ μ₁ μ₂ : ℝ}
    (q₁pos : 0 < q₁) (q₂pos : 0 < q₂)
    (lower₁ : B₁ = B₀ + h * q₁) (lower₂ : B₂ = B₁ + h * q₂)
    (triangular₁ : t₁ = t₀ + a * q₁) (triangular₂ : t₂ = t₁ + a * q₂)
    (mean₁ : q₁ * (2 * μ₁) =
      twiceTriangle B₁ - twiceTriangle B₀ - twiceTriangle t₁ + twiceTriangle t₀)
    (mean₂ : q₂ * (2 * μ₂) =
      twiceTriangle B₂ - twiceTriangle B₁ - twiceTriangle t₂ + twiceTriangle t₁) :
    2 * ((μ₁ - B₀) + (B₂ - μ₂)) = (q₁ + q₂) * (a ^ 2 - (h - 1) ^ 2 + 1) := by
  have first := twice_mean_formula (B := B₀) (t := t₀) (h := h) (a := a)
    (ne_of_gt q₁pos) (by simpa only [lower₁, triangular₁] using mean₁)
  have second := twice_mean_formula (B := B₁) (t := t₁) (h := h) (a := a)
    (ne_of_gt q₂pos) (by simpa only [lower₂, triangular₂] using mean₂)
  calc
    2 * ((μ₁ - B₀) + (B₂ - μ₂)) = (2 * μ₁ - 2 * μ₂) + 2 * (B₂ - B₀) := by ring
    _ = (q₁ + q₂) * (a ^ 2 - (h - 1) ^ 2 + 1) := by
      rw [first, second, lower₂, lower₁, triangular₁]
      ring

/-- The same identity with the common direction removed from the statement.
The collinearity hypotheses and the conclusion are cross-multiplied. -/
theorem lower_means_edge_identity_of_collinearity {B₀ B₁ B₂ t₀ t₁ t₂ q₁ q₂ μ₁ μ₂ : ℝ}
    (q₁pos : 0 < q₁) (q₂pos : 0 < q₂)
    (lower : q₂ * (B₁ - B₀) = q₁ * (B₂ - B₁))
    (triangular : q₂ * (t₁ - t₀) = q₁ * (t₂ - t₁))
    (mean₁ : q₁ * (2 * μ₁) =
      twiceTriangle B₁ - twiceTriangle B₀ - twiceTriangle t₁ + twiceTriangle t₀)
    (mean₂ : q₂ * (2 * μ₂) =
      twiceTriangle B₂ - twiceTriangle B₁ - twiceTriangle t₂ + twiceTriangle t₁) :
    2 * q₁ ^ 2 * ((μ₁ - B₀) + (B₂ - μ₂)) =
      (q₁ + q₂) * ((t₁ - t₀) ^ 2 - (B₁ - B₀ - q₁) ^ 2 + q₁ ^ 2) := by
  let h := (B₁ - B₀) / q₁
  let a := (t₁ - t₀) / q₁
  have hq := ne_of_gt q₁pos
  have hb : h * q₁ = B₁ - B₀ := div_mul_cancel₀ _ hq
  have ht : a * q₁ = t₁ - t₀ := div_mul_cancel₀ _ hq
  have hb' : B₂ - B₁ = h * q₂ := by
    apply mul_left_cancel₀ hq
    calc
      q₁ * (B₂ - B₁) = q₂ * (B₁ - B₀) := lower.symm
      _ = q₂ * (h * q₁) := by rw [hb]
      _ = q₁ * (h * q₂) := by ring
  have ht' : t₂ - t₁ = a * q₂ := by
    apply mul_left_cancel₀ hq
    calc
      q₁ * (t₂ - t₁) = q₂ * (t₁ - t₀) := triangular.symm
      _ = q₂ * (a * q₁) := by rw [ht]
      _ = q₁ * (a * q₂) := by ring
  have identity := lower_means_edge_identity q₁pos q₂pos
    (by linarith only [hb] : B₁ = B₀ + h * q₁)
    (by linarith only [hb'] : B₂ = B₁ + h * q₂)
    (by linarith only [ht] : t₁ = t₀ + a * q₁)
    (by linarith only [ht'] : t₂ = t₁ + a * q₂) mean₁ mean₂
  calc
    2 * q₁ ^ 2 * ((μ₁ - B₀) + (B₂ - μ₂)) =
      q₁ ^ 2 * (2 * ((μ₁ - B₀) + (B₂ - μ₂))) := by ring
    _ = q₁ ^ 2 * ((q₁ + q₂) * (a ^ 2 - (h - 1) ^ 2 + 1)) := by rw [identity]
    _ = (q₁ + q₂) * ((t₁ - t₀) ^ 2 - (B₁ - B₀ - q₁) ^ 2 + q₁ ^ 2) := by
      rw [← hb, ← ht]
      ring

/-- If each edge offset is at least `c` times its count, the same lower
bound passes to the weighted combination from the identity. -/
theorem lower_means_bound {B₀ B₂ μ₁ μ₂ q₁ q₂ h a c : ℝ}
    (q₁pos : 0 < q₁) (q₂pos : 0 < q₂)
    (identity : 2 * ((μ₁ - B₀) + (B₂ - μ₂)) =
      (q₁ + q₂) * (a ^ 2 - (h - 1) ^ 2 + 1))
    (edge₁ : c * q₁ ≤ μ₁ - B₀) (edge₂ : c * q₂ ≤ B₂ - μ₂) :
    2 * c ≤ a ^ 2 - (h - 1) ^ 2 + 1 := by
  have mul_bound : (q₁ + q₂) * (2 * c) ≤ (q₁ + q₂) * (a ^ 2 - (h - 1) ^ 2 + 1) := by
    calc
      (q₁ + q₂) * (2 * c) = 2 * (c * q₁ + c * q₂) := by ring
      _ ≤ 2 * ((μ₁ - B₀) + (B₂ - μ₂)) := by linarith only [edge₁, edge₂]
      _ = (q₁ + q₂) * (a ^ 2 - (h - 1) ^ 2 + 1) := identity
  exact le_of_mul_le_mul_left mul_bound (add_pos q₁pos q₂pos)

/-- The edge bounds furnished by spacing two between odd primes. -/
theorem lower_means_square_bound {B₀ B₂ μ₁ μ₂ q₁ q₂ h a : ℝ}
    (q₁pos : 0 < q₁) (q₂pos : 0 < q₂)
    (identity : 2 * ((μ₁ - B₀) + (B₂ - μ₂)) =
      (q₁ + q₂) * (a ^ 2 - (h - 1) ^ 2 + 1))
    (edge₁ : q₁ ≤ μ₁ - B₀) (edge₂ : q₂ ≤ B₂ - μ₂) : (h - 1) ^ 2 + 1 ≤ a ^ 2 := by
  have bound := lower_means_bound (c := 1) q₁pos q₂pos identity
     (by simpa only [one_mul] using edge₁) (by simpa only [one_mul] using edge₂)
  linarith only [bound]

#print axioms lower_means_edge_identity
#print axioms lower_means_edge_identity_of_collinearity
#print axioms lower_means_bound
#print axioms lower_means_square_bound

end OMA.S_mo_212985.CollinearMeans
