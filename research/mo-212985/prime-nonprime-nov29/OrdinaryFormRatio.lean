import BaseDaProva

namespace OMA.S_mo_212985.OrdinaryFormRatio

open Progress

/-- A strict product bound forces a lower bound on the ratio of the larger coordinate. -/
theorem ratio_from_product {k m n : ℤ} (hk : 1 ≤ k) (hm : 0 < m) (hnm : n ≤ m)
    (hproduct : (k + 1) ^ 2 * (m * n) < k * (m + n) ^ 2) : k * n < m := by
  by_contra! hkn
  have hkm : 0 ≤ k * m - n := by
    have hnonneg := mul_nonneg (sub_nonneg.mpr hk) hm.le
    nlinarith only [hnm, hnonneg]
  have hsign := mul_nonneg hkm (sub_nonneg.mpr hkn)
  have hidentity :
      (k + 1) ^ 2 * (m * n) - k * (m + n) ^ 2 = (k * m - n) * (k * n - m) := by
    ring
  linarith only [hproduct, hsign, hidentity]

/-- The ordinary lower-prefix identity converts a prime-mass bound to a ratio. -/
theorem lower_prefix_ratio {B t : ℕ} {k : ℤ} (hk : 1 ≤ k)
    (hit : others (B : ℤ) = total (t : ℤ))
    (hmass : (k + 1) ^ 2 * (2 * primes (B : ℤ)) < k * (2 * (B : ℤ) + 1) ^ 2) :
    k * ((B : ℤ) - (t : ℤ)) < (B : ℤ) + (t : ℤ) + 1 := by
  let m : ℤ := (B : ℤ) + (t : ℤ) + 1
  let n : ℤ := (B : ℤ) - (t : ℤ)
  have hm : 0 < m := by
    dsimp [m]
    omega
  have hnm : n ≤ m := by
    dsimp [m, n]
    omega
  have hproduct : m * n = 2 * primes (B : ℤ) := by
    dsimp [m, n]
    nlinarith only [partition (B : ℤ), twice_total B, twice_total t, hit]
  have hsum : m + n = 2 * (B : ℤ) + 1 := by
    dsimp [m, n]
    ring
  have hnormalized : (k + 1) ^ 2 * (m * n) < k * (m + n) ^ 2 := by
    rw [hproduct, hsum]
    exact hmass
  exact ratio_from_product hk hm hnm hnormalized

/-- The explicit prime-mass bound excludes ratios at most eighty. -/
theorem lower_prefix_ratio_gt_eighty {B t : ℕ}
    (hit : others (B : ℤ) = total (t : ℤ))
    (hmass : 6561 * (8 * primes (B : ℤ)) < 320 * (2 * (B : ℤ) + 1) ^ 2) :
    80 * ((B : ℤ) - (t : ℤ)) < (B : ℤ) + (t : ℤ) + 1 := by
  apply lower_prefix_ratio (by decide) hit
  norm_num
  linarith only [hmass]

/-- Dividing both centered factors by a positive scale preserves the inequality. -/
theorem normalized_lower_prefix_ratio_gt_eighty {B t : ℕ} {g m n : ℤ}
    (hit : others (B : ℤ) = total (t : ℤ))
    (hmass : 6561 * (8 * primes (B : ℤ)) < 320 * (2 * (B : ℤ) + 1) ^ 2)
    (hg : 0 < g) (hm : (B : ℤ) + (t : ℤ) + 1 = g * m)
    (hn : (B : ℤ) - (t : ℤ) = g * n) :
    80 * n < m := by
  have h := lower_prefix_ratio_gt_eighty hit hmass
  rw [hm, hn] at h
  apply (mul_lt_mul_iff_right₀ hg).mp
  calc
    g * (80 * n) = 80 * (g * n) := by ring
    _ < g * m := h

#print axioms ratio_from_product
#print axioms lower_prefix_ratio
#print axioms lower_prefix_ratio_gt_eighty
#print axioms normalized_lower_prefix_ratio_gt_eighty

end OMA.S_mo_212985.OrdinaryFormRatio
