import LogPrimeMass

namespace LogPrimeMass

open Real

/-- A lower triangular/nonprime coincidence has a small index difference. -/
theorem lower_scales {b : ℕ} {t : ℝ} (hb : 400000000 ≤ b) (order : t ≤ b) (t0 : 0 ≤ t)
    (pair : 2 * mass b = ((b : ℝ)-t) * (b+t+1)) :
    (23/25 : ℝ) * b ≤ t ∧ ((b : ℝ)-t) * log b ≤ (3/2 : ℝ) * b ∧
      60 * log b ≤ b := by
  have big : (400000000 : ℝ) ≤ b := by exact_mod_cast hb
  have b0 : (0 : ℝ) < b := by linarith
  obtain ⟨loglo, loghi⟩ := log_bounds big
  have logpos : 0 < log (b : ℝ) := by linarith
  have hi := upper (show 4 ≤ b by omega)
  have band : (((b : ℝ)-t) * (b+t+1)) * log b ≤ 2.78 * (b : ℝ)^2 := by
    rw [← pair]
    linarith
  have low : (23/25 : ℝ) * b ≤ t := by
    by_contra! tooSmall
    have s := mul_self_lt_mul_self t0 tooSmall
    have hnon : 0 ≤ ((b : ℝ)-t) * (b+t+1) :=
      mul_nonneg (sub_nonneg.mpr order) (by linarith)
    have step := mul_le_mul_of_nonneg_left loglo hnon
    nlinarith only [s, band, step, order, sq_pos_of_pos b0]
  refine ⟨low, ?_, ?_⟩
  · have diffnon := mul_nonneg (sub_nonneg.mpr order) logpos.le
    have mult := mul_le_mul_of_nonneg_left (show 1.92*(b:ℝ) ≤ b+t+1 by linarith) diffnon
    have res : (((b : ℝ)-t)*log b) * b ≤ ((3/2 : ℝ)*b) * b := by
      nlinarith only [band, mult, sq_nonneg (b : ℝ)]
    exact le_of_mul_le_mul_right res b0
  · have root : √(b : ℝ) ≤ b := by
      nlinarith [sq_sqrt b0.le, sq_nonneg (√(b : ℝ)-1)]
    linarith

private lemma log_at_scale {b : ℝ} (big : 400000000 ≤ b) :
    log (0.6 * b * log b) ≤ 1.15 * log b := by
  have b0 : 0 < b := by linarith
  have L := (log_bounds big).1
  have l0 : 0 < log b := by linarith
  have h := log_le_sub_one_of_pos (show 0 < (0.6 * log b) / 16 by positivity)
  rw [log_div (by positivity) (by norm_num)] at h
  have h16 : log (16 : ℝ) ≤ 2.8 := by
    rw [show (16 : ℝ) = 2^4 by norm_num, log_pow]
    norm_num
    linarith [log_two_lt_d9]
  rw [show 0.6 * b * log b = b * (0.6 * log b) by ring,
    log_mul b0.ne' (by positivity)]
  linarith

/-- At any crossing below a triangular bound, the terminal prime fits the spacing estimate. -/
theorem upper_cut_scale {b p : ℕ} (hb : 400000000 ≤ b)
    (crossing : mass p ≤ (b : ℝ)*(b+1)/2 + p) :
    (p : ℝ) < (3/5 : ℝ) * b * log b := by
  have big : (400000000 : ℝ) ≤ b := by exact_mod_cast hb
  have b0 : 0 < (b : ℝ) := by linarith
  have L := (log_bounds big).1
  have L0 : 0 < log (b : ℝ) := by linarith
  by_contra! high
  let z : ℝ := (3/5 : ℝ) * b * log b
  change z ≤ p at high
  have large : 11.64 * (b : ℝ) ≤ z := by
    dsimp [z]
    linarith only [mul_le_mul_of_nonneg_left L b0.le]
  have bz : (b : ℝ) ≤ z := by linarith
  have pBig : 400000000 ≤ p := by exact_mod_cast big.trans (bz.trans high)
  have zpos : 0 < z := b0.trans_le bz
  have ppos : 0 < (p : ℝ) := zpos.trans_le high
  have zdom : exp 1 ≤ z := by linarith [exp_one_lt_three]
  have mono := log_div_self_antitoneOn zdom (zdom.trans high) high
  have ratio := (div_le_div_iff₀ ppos zpos).mp mono
  have atZ : log z ≤ 1.15 * log b := by
    simpa only [z, show (3/5 : ℝ) = 0.6 by norm_num] using log_at_scale big
  have refined : log (p : ℝ) * b ≤ 1.92 * p := by
    apply le_of_mul_le_mul_right _ L0
    dsimp [z] at ratio
    nlinarith only [ratio, mul_le_mul_of_nonneg_right atZ ppos.le,
      mul_nonneg ppos.le L0.le]
  have lp := log_pos (by linarith : 1 < (p : ℝ))
  have lc := lower pBig
  have chain := mul_le_mul_of_nonneg_right crossing lp.le
  have after := mul_le_mul_of_nonneg_right (lc.trans chain) b0.le
  have bound := mul_le_mul_of_nonneg_left refined
    (show 0 ≤ (b : ℝ)*(b+1)/2+p by positivity)
  have reduced : (0.085*(p:ℝ)*b)*p ≤ (1.92*((b:ℝ)*(b+1)/2+p))*p := by
    nlinarith only [after, bound]
  have simple := le_of_mul_le_mul_right reduced ppos
  have smallP := mul_le_mul_of_nonneg_right (show (1.92 : ℝ) ≤ 0.001 * b by linarith) ppos.le
  have smallB := mul_le_mul_of_nonneg_right (show (0.96 : ℝ) ≤ 0.001 * b by linarith) b0.le
  have bigP := mul_le_mul_of_nonneg_right (large.trans high) b0.le
  nlinarith only [simple, smallP, smallB, bigP, sq_pos_of_pos b0]

end LogPrimeMass
