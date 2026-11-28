import BaseDaProva

namespace OMA.S_mo_212985.TerminalBound

open scoped BigOperators

/-- Sum of the positive integers at most `n` that are coprime to `210`. -/
def wheelSum (n : ℕ) : ℕ :=
  ∑ m ∈ (Finset.range (n + 1)).filter (fun m => m.Coprime 210), m

private def addEligible (n : ℕ) (totals : ℕ × ℕ) : ℕ × ℕ :=
  if n.Coprime 210 then (totals.1 + 1, totals.2 + n) else totals

private def moments : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | n + 1 => addEligible (n + 1) (moments n)

private theorem wheelSum_eq_moments (n : ℕ) : wheelSum n = (moments n).2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hnot : n + 1 ∉ (Finset.range (n + 1)).filter (fun m => m.Coprime 210) := by simp
    rw [wheelSum, Finset.range_add_one, Finset.filter_insert, moments, addEligible]
    by_cases h : (n + 1).Coprime 210
    · rw [if_pos h, if_pos h, Finset.sum_insert hnot]
      change n + 1 + wheelSum n = (moments n).2 + (n + 1)
      rw [ih, add_comm]
    · rw [if_neg h, if_neg h]
      exact ih

private theorem moments_shift (q r : ℕ) :
    moments (210 * q + r) =
      ((moments (210 * q)).1 + (moments r).1,
        (moments (210 * q)).2 + 210 * q * (moments r).1 + (moments r).2) := by
  induction r with
  | zero => simp [moments]
  | succ r ih =>
    have heligible : (210 * q + r + 1).Coprime 210 ↔ (r + 1).Coprime 210 := by
      rw [show 210 * q + r + 1 = (r + 1) + q * 210 by omega]
      exact Nat.coprime_add_mul_right_left (r + 1) 210 q
    rw [show 210 * q + (r + 1) = (210 * q + r) + 1 by omega]
    simp only [moments, ih, addEligible, heligible]
    split
    all_goals simp only
    all_goals
      congr 1
      all_goals ring

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2000000 in
private theorem one_period : moments 210 = (48, 5040) := by decide +kernel

private theorem moments_at_period (q : ℕ) : moments (210 * q) = (48 * q, 5040 * q ^ 2) := by
  induction q with
  | zero => decide
  | succ q ih =>
    rw [show 210 * (q + 1) = 210 * q + 210 by omega, moments_shift, ih, one_period]
    congr 1
    all_goals ring

private abbrev withinBounds (r : ℕ) (totals : ℕ × ℕ) : Prop :=
  35 * totals.1 ≤ 8 * r + 70 ∧ 8 * (r + 1) ≤ 35 * totals.1 + 70 ∧
  35 * totals.2 ≤ 4 * r ^ 2 + 70 * r ∧
  4 * (r + 1) ^ 2 ≤ 35 * totals.2 + 70 * (r + 1)

private def checkPrefixes : ℕ → ℕ → ℕ × ℕ → Bool
  | 0, r, totals => decide (withinBounds r totals)
  | fuel + 1, r, totals =>
      decide (withinBounds r totals) && checkPrefixes fuel (r + 1) (addEligible (r + 1) totals)

private theorem checked_prefix {fuel r s : ℕ} (lo : r ≤ s) (hi : s ≤ r + fuel)
    (checked : checkPrefixes fuel r (moments r) = true) : withinBounds s (moments s) := by
  induction fuel generalizing r with
  | zero =>
    have hs : s = r := by omega
    subst s
    exact of_decide_eq_true checked
  | succ fuel ih =>
    rw [checkPrefixes, Bool.and_eq_true] at checked
    by_cases hs : s = r
    · subst s
      exact of_decide_eq_true checked.1
    · apply ih (r := r + 1) (by omega) (by omega)
      exact checked.2

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2000000 in
private theorem checked_period : checkPrefixes 209 0 (moments 0) = true := by decide +kernel

private theorem partial_discrepancy {r : ℕ} (hr : r ≤ 209) {s : ℚ}
    (hs : (r : ℚ) ≤ s) (hs' : s ≤ (r : ℚ) + 1) :
    |((moments r).1 : ℚ) - (8 / 35 : ℚ) * s| ≤ 2 ∧
      |((moments r).2 : ℚ) - (4 / 35 : ℚ) * s ^ 2| ≤ 2 * s := by
  obtain ⟨hc₁, hc₂, hv₁, hv₂⟩ := checked_prefix (Nat.zero_le r) (by simpa using hr) checked_period
  have hc₁Q : (35 : ℚ) * (moments r).1 ≤ 8 * (r : ℚ) + 70 := by exact_mod_cast hc₁
  have hc₂Q : (8 : ℚ) * ((r : ℚ) + 1) ≤ 35 * (moments r).1 + 70 := by exact_mod_cast hc₂
  have hv₁Q : (35 : ℚ) * (moments r).2 ≤ 4 * (r : ℚ) ^ 2 + 70 * (r : ℚ) := by exact_mod_cast hv₁
  have hv₂Q : (4 : ℚ) * ((r : ℚ) + 1) ^ 2 ≤ 35 * (moments r).2 + 70 * ((r : ℚ) + 1) := by
    exact_mod_cast hv₂
  have hs₀ : 0 ≤ s := (Nat.cast_nonneg r).trans hs
  refine ⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith only [hc₂Q, hs']
  · linarith only [hc₁Q, hs]
  · by_cases hsmall : s ≤ 35 / 2
    · have hp := mul_nonneg hs₀ (show 0 ≤ 70 - 4 * s by linarith only [hsmall])
      have hv₀ : (0 : ℚ) ≤ (moments r).2 := Nat.cast_nonneg _
      nlinarith only [hp, hv₀]
    · have hp := mul_nonneg (sub_nonneg.mpr hs')
        (show 0 ≤ 4 * ((r : ℚ) + 1 + s) - 70 by linarith only [hs', hsmall])
      nlinarith only [hp, hv₂Q]
  · have hp := mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ s + (r : ℚ) by positivity)
    nlinarith only [hp, hv₁Q, hs]

private theorem moments_discrepancy (q r : ℕ) (hr : r ≤ 209) {s : ℚ}
    (hs : (r : ℚ) ≤ s) (hs' : s ≤ (r : ℚ) + 1) :
    |((moments (210 * q + r)).2 : ℚ) - (4 / 35 : ℚ) * (210 * (q : ℚ) + s)^2| ≤
      2 * (210 * (q : ℚ) + s) := by
  obtain ⟨hc, hv⟩ := partial_discrepancy hr hs hs'
  have hsplit :
      ((moments (210 * q + r)).2 : ℚ) - (4 / 35 : ℚ) * (210 * (q : ℚ) + s)^2 =
        (210 * (q : ℚ)) * (((moments r).1 : ℚ) - (8 / 35 : ℚ) * s) +
          (((moments r).2 : ℚ) - (4 / 35 : ℚ) * s^2) := by
    rw [moments_shift, moments_at_period]
    push_cast
    ring
  rw [hsplit]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_nonneg (show 0 ≤ 210 * (q : ℚ) by positivity)]
  calc
    210 * (q : ℚ) * |((moments r).1 : ℚ) - (8 / 35 : ℚ) * s| +
        |((moments r).2 : ℚ) - (4 / 35 : ℚ) * s^2|
      ≤ 210 * (q : ℚ) * 2 + 2 * s :=
        add_le_add (mul_le_mul_of_nonneg_left hc (by positivity)) hv
    _ = 2 * (210 * (q : ℚ) + s) := by ring

/-- The discrepancy of the modulus-`210` wheel after scaling by `l`. -/
theorem wheel_discrepancy (n l : ℕ) (hl : 0 < l) :
    |(l : ℚ) * (wheelSum (n / l) : ℚ) - (4 / 35 : ℚ) * (n : ℚ)^2 / (l : ℚ)| ≤ 2 * (n : ℚ) := by
  let q := (n / l) / 210
  let r := (n / l) % 210
  let y : ℚ := (n : ℚ) / (l : ℚ)
  let s : ℚ := y - 210 * (q : ℚ)
  have hlQ : (0 : ℚ) < (l : ℚ) := by exact_mod_cast hl
  have hdecomp : 210 * q + r = n / l := by dsimp [q, r]; omega
  have hr : r ≤ 209 := by dsimp [r]; omega
  have hnlo : (n / l) * l ≤ n := Nat.div_mul_le_self n l
  have hnhi : n < (n / l + 1) * l := (Nat.div_lt_iff_lt_mul hl).mp (Nat.lt_succ_self _)
  have hylo : ((n / l : ℕ) : ℚ) ≤ y := (le_div_iff₀ hlQ).mpr (by exact_mod_cast hnlo)
  have hyhi : y ≤ ((n / l : ℕ) : ℚ) + 1 :=
    ((div_lt_iff₀ hlQ).mpr (by exact_mod_cast hnhi)).le
  have hdecompQ : 210 * (q : ℚ) + (r : ℚ) = ((n / l : ℕ) : ℚ) := by exact_mod_cast hdecomp
  have hs : (r : ℚ) ≤ s := by dsimp [s]; linarith only [hdecompQ, hylo]
  have hs' : s ≤ (r : ℚ) + 1 := by dsimp [s]; linarith only [hdecompQ, hyhi]
  have h := moments_discrepancy q r hr hs hs'
  rw [hdecomp, ← wheelSum_eq_moments, show 210 * (q : ℚ) + s = y by dsimp [s]; ring] at h
  have hscale : (l : ℚ) * y = (n : ℚ) := by dsimp [y]; field_simp [ne_of_gt hlQ]
  calc
    |(l : ℚ) * (wheelSum (n / l) : ℚ) - (4 / 35 : ℚ) * (n : ℚ)^2 / (l : ℚ)|
      = (l : ℚ) * |(wheelSum (n / l) : ℚ) - (4 / 35 : ℚ) * y^2| := by
        rw [← abs_of_pos hlQ, ← abs_mul, abs_of_pos hlQ, mul_sub]
        congr 1
        dsimp [y]
        field_simp [ne_of_gt hlQ]
    _ ≤ (l : ℚ) * (2 * y) := mul_le_mul_of_nonneg_left h hlQ.le
    _ = 2 * (n : ℚ) := by linarith only [hscale]

/-- The scaled discrepancy stated directly for the filtered sum. -/
theorem wheel_discrepancy_sum (n l : ℕ) (hl : 0 < l) :
    |(l : ℚ) * (↑(∑ m ∈ (Finset.range (n / l + 1)).filter (fun m => m.Coprime 210), m) : ℚ) -
      (4 / 35 : ℚ) * (n : ℚ)^2 / (l : ℚ)| ≤ 2 * (n : ℚ) :=
  wheel_discrepancy n l hl

end OMA.S_mo_212985.TerminalBound

#print axioms OMA.S_mo_212985.TerminalBound.wheel_discrepancy_sum
