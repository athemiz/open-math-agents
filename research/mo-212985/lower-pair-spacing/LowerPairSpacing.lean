import BaseDaProva
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OMA.S_mo_212985.LowerPairSpacing

open Progress

private theorem total_difference (x y : ℕ) :
    2 * (total (y : ℤ) - total (x : ℤ)) =
      ((y : ℤ) - x) * ((y : ℤ) + x + 1) := by
  nlinarith only [twice_total x, twice_total y]

private theorem total_lt_iff {x y : ℕ} : total (x : ℤ) < total (y : ℤ) ↔ x < y := by
  have difference := total_difference x y
  have positive : 0 < (y : ℤ) + x + 1 := by omega
  constructor
  · intro order
    have prod : 0 < ((y : ℤ) - x) * ((y : ℤ) + x + 1) := by omega
    have first := pos_of_mul_pos_left prod positive.le
    omega
  · intro order
    have prod := mul_pos (show 0 < (y : ℤ) - x by omega) positive
    omega

private theorem index_factors {t B a c : ℕ} {Y U Z : ℤ}
    (at_t : total (t : ℤ) = Y) (at_B : total (B : ℤ) = Y + U)
    (at_a : total (a : ℤ) = Z) (at_c : total (c : ℤ) = Z + U) :
    ((B : ℤ) - t) * ((B : ℤ) + t + 1) = ((c : ℤ) - a) * ((c : ℤ) + a + 1) := by
  have first := total_difference t B
  have second := total_difference a c
  rw [at_B, at_t] at first
  rw [at_c, at_a] at second
  omega

private theorem lower_index_gap {t B a c : ℕ} (tB : t < B) (atOrder : a < t) (cB : c < B)
    (factors : ((B : ℤ) - t) * ((B : ℤ) + t + 1) = ((c : ℤ) - a) * ((c : ℤ) + a + 1)) :
    ((B : ℤ) + 1) ≤ ((t : ℤ) - a) * ((B : ℤ) - t + 1) := by
  let h : ℤ := (B : ℤ) - t
  let k : ℤ := (c : ℤ) - a
  let J : ℤ := (B : ℤ) + t + 1
  let K : ℤ := (c : ℤ) + a + 1
  have localFactors : h * J = k * K := factors
  have hpos : 0 < h := by dsimp [h]; omega
  have Kpos : 0 < K := by dsimp [K]; omega
  have slopes : K < J := by dsimp [K, J]; omega
  have order : h < k := by
    have less : h * K < h * J := mul_lt_mul_of_pos_left slopes hpos
    rw [localFactors] at less
    exact lt_of_mul_lt_mul_right less Kpos.le
  have size : J ≤ (h + 1) * (J - K) := by
    have prod := mul_nonneg (show 0 ≤ k - h - 1 by omega) Kpos.le
    have identity : (h + 1) * (J - K) - J = (k - h - 1) * K := calc
      _ = h * J - (h + 1) * K := by ring
      _ = _ := by rw [localFactors]; ring
    omega
  have extra : h + 1 ≤ (h + 1) * (k - h) := by
    have prod := mul_le_mul_of_nonneg_left (show 1 ≤ k - h by omega) (show 0 ≤ h + 1 by omega)
    simpa only [mul_one] using prod
  have distances : J - K + (k - h) = 2 * ((t : ℤ) - a) := by dsimp [J, K, k, h]; omega
  have center : J + (h + 1) = 2 * ((B : ℤ) + 1) := by dsimp [J, h]; omega
  have summed : J + (h + 1) ≤ (h + 1) * (J - K + (k - h)) := by
    rw [mul_add]
    exact add_le_add size extra
  rw [center, distances] at summed
  change (B : ℤ) + 1 ≤ ((t : ℤ) - a) * (h + 1)
  nlinarith only [summed]

private theorem upper_index_gap {t B a c : ℕ} (tB : t < B) (ta : t < a) (Bc : B < c) (ac : a < c)
    (factors : ((B : ℤ) - t) * ((B : ℤ) + t + 1) = ((c : ℤ) - a) * ((c : ℤ) + a + 1)) :
    2 ≤ (B : ℤ) - t ∧ (B : ℤ) ≤ ((a : ℤ) - t) * ((B : ℤ) - t - 1) := by
  let h : ℤ := (B : ℤ) - t
  let k : ℤ := (c : ℤ) - a
  let J : ℤ := (B : ℤ) + t + 1
  let K : ℤ := (c : ℤ) + a + 1
  have localFactors : h * J = k * K := factors
  have kpos : 0 < k := by dsimp [k]; omega
  have Jpos : 0 < J := by dsimp [J]; omega
  have Kpos : 0 < K := by dsimp [K]; omega
  have slopes : J < K := by dsimp [K, J]; omega
  have order : k < h := by
    have less : k * J < k * K := mul_lt_mul_of_pos_left slopes kpos
    rw [← localFactors] at less
    exact lt_of_mul_lt_mul_right less Jpos.le
  have size : J ≤ (h - 1) * (K - J) := by
    have prod := mul_nonneg (show 0 ≤ h - 1 - k by omega) Kpos.le
    have identity : (h - 1) * (K - J) - J = (h - 1 - k) * K := calc
      _ = (h - 1) * K - h * J := by ring
      _ = _ := by rw [localFactors]; ring
    omega
  have extra : h - 1 ≤ (h - 1) * (h - k) := by
    have prod := mul_le_mul_of_nonneg_left (show 1 ≤ h - k by omega) (show 0 ≤ h - 1 by omega)
    simpa only [mul_one] using prod
  have distances : K - J + (h - k) = 2 * ((a : ℤ) - t) := by dsimp [J, K, k, h]; omega
  have center : J + (h - 1) = 2 * (B : ℤ) := by dsimp [J, h]; omega
  have summed : J + (h - 1) ≤ (h - 1) * (K - J + (h - k)) := by
    rw [mul_add]
    exact add_le_add size extra
  rw [center, distances] at summed
  change 2 ≤ h ∧ (B : ℤ) ≤ ((a : ℤ) - t) * (h - 1)
  exact ⟨by omega, by nlinarith only [summed]⟩

/-- The explicit one-sided separation for a smaller triangular pair of the same difference. -/
theorem downward_separation {t B a c : ℕ} {Y U Z : ℤ} (tB : t < B)
    (at_t : total (t : ℤ) = Y) (at_B : total (B : ℤ) = Y + U)
    (at_a : total (a : ℤ) = Z) (at_c : total (c : ℤ) = Z + U) (below : Z < Y) :
    (2 * ((B : ℤ) - t) + 1) * (t : ℤ) * ((B : ℤ) + 1) ≤
      2 * ((B : ℤ) - t + 1)^2 * (Y - Z) := by
  have lessA : a < t := total_lt_iff.mp (by rw [at_a, at_t]; exact below)
  have lessC : c < B := total_lt_iff.mp (by rw [at_c, at_B]; omega)
  let d : ℤ := (B : ℤ) - t + 1
  have minIndex : (B : ℤ) + 1 ≤ ((t : ℤ) - a) * d :=
    lower_index_gap tB lessA lessC (index_factors at_t at_B at_a at_c)
  have wide : (B : ℤ) + 1 ≤ ((t : ℤ) + a + 1) * d := minIndex.trans
    (mul_le_mul_of_nonneg_right (by omega) (show 0 ≤ d by dsimp [d]; omega))
  have prod := mul_nonneg (sub_nonneg.mpr minIndex) (sub_nonneg.mpr wide)
  have diff := total_difference a t
  rw [at_t, at_a] at diff
  have identity :
      2 * d^2 * (Y - Z) - (2 * ((B : ℤ) - t) + 1) * (t : ℤ) * ((B : ℤ) + 1) =
        (((t : ℤ) - a) * d - ((B : ℤ) + 1)) * (((t : ℤ) + a + 1) * d - ((B : ℤ) + 1)) := by
    rw [show 2 * d^2 * (Y - Z) = d^2 * (2 * (Y - Z)) by ring, diff]
    dsimp [d]
    ring
  change (2 * ((B : ℤ) - t) + 1) * (t : ℤ) * ((B : ℤ) + 1) ≤ 2 * d^2 * (Y - Z)
  exact sub_nonneg.mp (identity.symm ▸ prod)

/-- The explicit one-sided separation for a larger triangular pair of the same difference. -/
theorem upward_separation {t B a c : ℕ} {Y U Z : ℤ} (tB : t < B)
    (at_t : total (t : ℤ) = Y) (at_B : total (B : ℤ) = Y + U)
    (at_a : total (a : ℤ) = Z) (at_c : total (c : ℤ) = Z + U) (above : Y < Z) :
    2 ≤ (B : ℤ) - t ∧ (2 * ((B : ℤ) - t) - 1) * ((t : ℤ) + 1) * (B : ℤ) ≤
      2 * ((B : ℤ) - t - 1)^2 * (Z - Y) := by
  have lessA : t < a := total_lt_iff.mp (by rw [at_t, at_a]; exact above)
  have lessC : B < c := total_lt_iff.mp (by rw [at_B, at_c]; omega)
  have posU : Y < Y + U := by
    have gap := total_lt_iff.mpr tB
    rwa [at_t, at_B] at gap
  have ac : a < c := total_lt_iff.mp (by rw [at_a, at_c]; omega)
  let d : ℤ := (B : ℤ) - t - 1
  obtain ⟨h2, minIndex⟩ := upper_index_gap tB lessA lessC ac (index_factors at_t at_B at_a at_c)
  have hi : (B : ℤ) ≤ ((a : ℤ) - t) * d := minIndex
  have second : 0 ≤ ((a : ℤ) + t + 1) * d + B := by
    have prod := mul_nonneg (show 0 ≤ (a : ℤ) + t + 1 by omega) (show 0 ≤ d by dsimp [d]; omega)
    omega
  have prod := mul_nonneg (sub_nonneg.mpr hi) second
  have diff := total_difference t a
  rw [at_a, at_t] at diff
  have identity :
      2 * d^2 * (Z - Y) - (2 * ((B : ℤ) - t) - 1) * ((t : ℤ) + 1) * (B : ℤ) =
        (((a : ℤ) - t) * d - B) * (((a : ℤ) + t + 1) * d + B) := by
    rw [show 2 * d^2 * (Z - Y) = d^2 * (2 * (Z - Y)) by ring, diff]
    dsimp [d]
    ring
  exact ⟨h2, sub_nonneg.mp (identity.symm ▸ prod)⟩

private theorem upper_domination {t B : ℕ} (h2 : 2 ≤ (B : ℤ) - t) (x : ℤ)
    (bound : (2 * ((B : ℤ) - t) - 1) * ((t : ℤ) + 1) * (B : ℤ) ≤
      2 * ((B : ℤ) - t - 1)^2 * x) :
    (2 * ((B : ℤ) - t) + 1) * (t : ℤ) * ((B : ℤ) + 1) ≤
      2 * ((B : ℤ) - t + 1)^2 * x := by
  let h : ℤ := (B : ℤ) - t
  have center : (t : ℤ) * ((B : ℤ) + 1) ≤ ((t : ℤ) + 1) * (B : ℤ) := by
    nlinarith only [h2]
  have factor : (2 * h + 1) * (h - 1)^2 ≤ (2 * h - 1) * (h + 1)^2 := by
    have large : 4 ≤ h^2 := by
      have prod := mul_nonneg (show 0 ≤ h - 2 by dsimp [h]; omega) (show 0 ≤ h + 2 by dsimp [h]; omega)
      nlinarith only [prod]
    nlinarith only [large]
  have compare : ((2 * h + 1) * (h - 1)^2) * ((t : ℤ) * ((B : ℤ) + 1)) ≤
      ((2 * h - 1) * (h + 1)^2) * (((t : ℤ) + 1) * (B : ℤ)) := by
    apply mul_le_mul factor center
    · exact mul_nonneg (by omega) (by omega)
    · exact mul_nonneg (by dsimp [h]; omega) (sq_nonneg _)
  have enlarged := mul_le_mul_of_nonneg_right bound (sq_nonneg (h + 1))
  have scale : 0 < (h - 1)^2 := pow_pos (by dsimp [h]; omega) 2
  change (2 * h + 1) * (t : ℤ) * ((B : ℤ) + 1) ≤ 2 * (h + 1)^2 * x
  apply le_of_mul_le_mul_right _ scale
  have first := compare.trans (show ((2 * h - 1) * (h + 1)^2) * (((t : ℤ) + 1) * (B : ℤ)) ≤
      2 * (h - 1)^2 * x * (h + 1)^2 by convert enlarged using 1; ring)
  convert first using 1 <;> ring

/-- The half-open interval of a single jump contains at most one pair of the fixed difference. -/
theorem unique_in_jump {t B a c : ℕ} {Y U Z S p : ℤ} (tB : t < B)
    (at_t : total (t : ℤ) = Y) (at_B : total (B : ℤ) = Y + U)
    (at_a : total (a : ℤ) = Z) (at_c : total (c : ℤ) = Z + U)
    (yLo : S - p < Y) (yHi : Y ≤ S) (zLo : S - p < Z) (zHi : Z ≤ S)
    (width : 2 * ((B : ℤ) - t + 1)^2 * p ≤ (2 * ((B : ℤ) - t) + 1) * (t : ℤ) * ((B : ℤ) + 1)) :
    Z = Y := by
  have pos : 0 < 2 * ((B : ℤ) - t + 1)^2 :=
    mul_pos (by decide) (pow_pos (by omega) 2)
  rcases lt_trichotomy Z Y with less | eq | more
  · have bound := downward_separation tB at_t at_B at_a at_c less
    exact ((not_le_of_gt (mul_lt_mul_of_pos_left (show Y - Z < p by omega) pos)) (width.trans bound)).elim
  · exact eq
  · obtain ⟨h2, bound⟩ := upward_separation tB at_t at_B at_a at_c more
    have symmetric := upper_domination h2 _ bound
    exact ((not_le_of_gt (mul_lt_mul_of_pos_left (show Z - Y < p by omega) pos)) (width.trans symmetric)).elim

/-- The product bound avoids a square in the sufficient condition for the jump width. -/
theorem width_of_product {t B : ℕ} {p : ℤ} (tB : t ≤ B) (p0 : 0 ≤ p)
    (product : ((B : ℤ) - t + 2) * p ≤ (t : ℤ) * ((B : ℤ) + 1)) :
    2 * ((B : ℤ) - t + 1)^2 * p ≤ (2 * ((B : ℤ) - t) + 1) * (t : ℤ) * ((B : ℤ) + 1) := by
  let h : ℤ := (B : ℤ) - t
  have h0 : 0 ≤ h := by dsimp [h]; omega
  have width : 2 * (h + 1)^2 ≤ (2 * h + 1) * (h + 2) := by nlinarith only [h0]
  change 2 * (h + 1)^2 * p ≤ (2 * h + 1) * (t : ℤ) * ((B : ℤ) + 1)
  calc
    _ ≤ ((2 * h + 1) * (h + 2)) * p := mul_le_mul_of_nonneg_right width p0
    _ = (2 * h + 1) * ((h + 2) * p) := by ring
    _ ≤ (2 * h + 1) * ((t : ℤ) * ((B : ℤ) + 1)) := mul_le_mul_of_nonneg_left product (by omega)
    _ = _ := by ring

/-- Convenient scale bounds with `L = log B` in the prime-sum application. -/
theorem product_of_scaled_bounds {t B p L : ℝ} (Lpos : 0 < L) (size : 60 * L ≤ B)
    (tB : t ≤ B) (tlarge : (23 / 25 : ℝ) * B ≤ t)
    (hsmall : (B - t) * L ≤ (3 / 2 : ℝ) * B) (psmall : p ≤ (3 / 5 : ℝ) * B * L) :
    (B - t + 2) * p ≤ t * (B + 1) := by
  have B0 : 0 ≤ B := by linarith only [Lpos, size]
  have scale : 0 ≤ (3 / 5 : ℝ) * B := mul_nonneg (by norm_num) B0
  have balance : (3 / 5 : ℝ) * B * ((3 / 2 : ℝ) * B + 2 * L) ≤ (23 / 25 : ℝ) * B^2 := by
    have multiplied := mul_le_mul_of_nonneg_left size B0
    nlinarith only [multiplied]
  have t0 : 0 ≤ t := by linarith only [B0, tlarge]
  calc
    _ ≤ (B - t + 2) * ((3 / 5 : ℝ) * B * L) := mul_le_mul_of_nonneg_left psmall (by linarith)
    _ = (3 / 5 : ℝ) * B * ((B - t) * L + 2 * L) := by ring
    _ ≤ (3 / 5 : ℝ) * B * ((3 / 2 : ℝ) * B + 2 * L) :=
      mul_le_mul_of_nonneg_left (add_le_add hsmall le_rfl) scale
    _ ≤ (23 / 25 : ℝ) * B^2 := balance
    _ ≤ t * B := by nlinarith only [mul_le_mul_of_nonneg_right tlarge B0]
    _ ≤ t * (B + 1) := mul_le_mul_of_nonneg_left (by linarith) t0

/-- At the top of the jump, both translated triangular values occur exactly at the anchor. -/
theorem jump_top_is_pair_iff {t B : ℕ} {Y U S p : ℤ} (tB : t < B)
    (at_t : total (t : ℤ) = Y) (at_B : total (B : ℤ) = Y + U)
    (yLo : S - p < Y) (yHi : Y ≤ S)
    (width : 2 * ((B : ℤ) - t + 1)^2 * p ≤ (2 * ((B : ℤ) - t) + 1) * (t : ℤ) * ((B : ℤ) + 1)) :
    (∃ a c : ℕ, total (a : ℤ) = S ∧ total (c : ℤ) = S + U) ↔ S = Y := by
  constructor
  · rintro ⟨a, c, at_a, at_c⟩
    exact unique_in_jump tB at_t at_B at_a at_c yLo yHi (by omega) le_rfl width
  · rintro rfl
    exact ⟨t, B, at_t, at_B⟩

#print axioms downward_separation
#print axioms upward_separation
#print axioms unique_in_jump
#print axioms width_of_product
#print axioms product_of_scaled_bounds
#print axioms jump_top_is_pair_iff

end OMA.S_mo_212985.LowerPairSpacing
