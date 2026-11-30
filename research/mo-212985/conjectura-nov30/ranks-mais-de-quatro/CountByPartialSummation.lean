import FourRanksTheta

namespace OMA.S_mo_212985.FourRanks

open Finset Real MeasureTheory

private theorem thetaLinearNat (n : ℕ) :
    Chebyshev.theta n ≤ (1.11 : ℝ) * n + 5000 := by
  by_cases hn : n = 0
  · subst n
    norm_num [Chebyshev.theta_eq_zero_of_le_one]
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn
  have hlognonneg : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
  have hpsi := (Chebyshev.theta_le_psi n).trans (psi_le_tight n hnpos)
  have log_cap : Real.log (16384 : ℝ) ≤ 10 := by
    rw [show (16384 : ℝ) = (2 : ℝ) ^ (14 : ℕ) by norm_num, Real.log_pow]
    norm_num
    linarith only [Real.log_two_lt_d9]
  by_cases h : n ≤ 268435456
  · have hbound : Real.log (n : ℝ) ≤ 20 := by
      calc
        _ ≤ Real.log (268435456 : ℝ) := Real.log_le_log (by positivity) (by exact_mod_cast h)
        _ = 2 * Real.log (16384 : ℝ) := by
          rw [show (268435456 : ℝ) = (16384 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
          norm_num
        _ ≤ _ := by linarith
    have hs : (Real.log (n : ℝ)) ^ 2 ≤ 20 ^ 2 := pow_le_pow_left₀ hlognonneg hbound 2
    linarith only [hpsi, hs, show (0 : ℝ) ≤ n by positivity]
  · have hsqrt : (16384 : ℝ) ≤ Real.sqrt n := by
      apply Real.le_sqrt_of_sq_le
      norm_num
      exact_mod_cast (show 268435456 ≤ n by omega)
    have hr := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt (n : ℝ) / 16384 by positivity)
    rw [Real.log_div (by positivity) (by norm_num)] at hr
    have hh : Real.log (n : ℝ) ≤ 20 * Real.sqrt n / 16384 := by
      rw [← Real.sq_sqrt (by positivity : (0 : ℝ) ≤ n), Real.log_pow]
      norm_num
      linarith only [hr, log_cap, hsqrt]
    have hs := pow_le_pow_left₀ hlognonneg hh 2
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)] at hs
    linarith only [hpsi, hs, show (0 : ℝ) ≤ n by positivity]

private theorem thetaLinear {x : ℝ} (hx : 0 ≤ x) :
    Chebyshev.theta x ≤ 1.11 * x + 5000 := by
  rw [Chebyshev.theta_eq_theta_coe_floor]
  have hf : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
  linarith only [thetaLinearNat ⌊x⌋₊, hf]

private noncomputable def weight (t : ℝ) : ℝ := Chebyshev.theta t / (t * Real.log t ^ 2)

private theorem integrablePiece {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable weight volume a b := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2
  exact (Chebyshev.integrableOn_theta_div_id_mul_log_sq b).mono_set
    (Set.Icc_subset_Icc_left ha)

private theorem pieceBound {a b l : ℝ} (ha : 2 ≤ a) (hab : a ≤ b)
    (hl : 0 < l) (hla : l ≤ Real.log a) :
    (∫ t in a..b, weight t) ≤ (b - a) * ((1.11 + 5000 / a) / l^2) := by
  calc
    _ ≤ ∫ _ in a..b, (1.11 + 5000 / a) / l^2 := by
      apply intervalIntegral.integral_mono_on hab (integrablePiece ha hab) intervalIntegrable_const
      intro t ht
      have ht0 : 0 < t := by linarith [ht.1]
      have ha0 : 0 < a := by linarith
      have hlog : l ≤ Real.log t := hla.trans (Real.log_le_log ha0 ht.1)
      have hlog0 : 0 < Real.log t := hl.trans_le hlog
      have hsq : l^2 ≤ (Real.log t)^2 := pow_le_pow_left₀ hl.le hlog 2
      have ha' : (5000 : ℝ) / t ≤ 5000 / a :=
        div_le_div_of_nonneg_left (by norm_num) ha0 ht.1
      calc
        weight t ≤ (1.11 * t + 5000) / (t * Real.log t ^ 2) :=
          div_le_div_of_nonneg_right (thetaLinear ht0.le) (by positivity)
        _ = (1.11 + 5000 / t) / (Real.log t ^ 2) := by
          field_simp
        _ ≤ (1.11 + 5000 / a) / (Real.log t ^ 2) :=
          div_le_div_of_nonneg_right (by linarith only [ha']) (by positivity)
        _ ≤ (1.11 + 5000 / a) / l^2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]

private noncomputable def budget (k : ℕ) : ℝ :=
  (1.11 * 2^k + 2500) / (0.6931 * ((k : ℝ) + 1))^2 +
  (1.11 * 2^k + 5000/3) / (0.6931 * ((k : ℝ) + 1) + 0.4038)^2

private theorem logPowerBelow (k : ℕ) :
    (0.6931 : ℝ) * k ≤ Real.log ((2 : ℝ)^k) := by
  rw [Real.log_pow, mul_comm]
  exact mul_le_mul_of_nonneg_left log_two_bounds.1.le (by positivity)

private theorem dyadicBudget (k : ℕ) :
    (∫ t in (2 : ℝ)^(k+1)..(2 : ℝ)^(k+2), weight t) ≤ budget k := by
  let a : ℝ := 2^(k+1)
  let m : ℝ := 3*2^k
  let b : ℝ := 2^(k+2)
  have h₂ : (0 : ℝ) < (2 : ℝ)^k := by positivity
  have h₂' : (1 : ℝ) ≤ (2 : ℝ)^k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hrepr₁ : a = 2 * 2^k := by simp [a, pow_succ']
  have hrepr₂ : b = 4 * 2^k := by simp [b, pow_add]; ring
  have ha : 2 ≤ a := by linarith only [hrepr₁, h₂']
  have ham : a ≤ m := by dsimp [m]; linarith only [hrepr₁, h₂]
  have hmb : m ≤ b := by dsimp [m]; linarith only [hrepr₂, h₂]
  have hl₁ : (0.6931 : ℝ) * ((k : ℝ) + 1) ≤ Real.log a := by
    simpa [a, Nat.cast_succ] using logPowerBelow (k+1)
  have hl₂ : (0.6931 : ℝ) * ((k : ℝ) + 1) + 0.4038 ≤ Real.log m := by
    dsimp [m]
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    linarith only [log_three_bounds.1, mul_le_mul_of_nonneg_left log_two_bounds.1.le
      (show 0 ≤ (k : ℝ) by positivity)]
  have left := pieceBound ha ham (by positivity) hl₁
  have right := pieceBound (ha.trans ham) hmb (by positivity) hl₂
  have numLeft : (m-a) * (1.11 + 5000/a) = 1.11*(2:ℝ)^k + 2500 := by
    rw [hrepr₁]
    dsimp [m]
    field_simp
    ring
  have numRight : (b-m) * (1.11 + 5000/m) = 1.11*(2:ℝ)^k + 5000/3 := by
    rw [hrepr₂]
    dsimp [m]
    field_simp
    ring
  change (∫ t in a..b, weight t) ≤ budget k
  rw [← intervalIntegral.integral_add_adjacent_intervals (integrablePiece ha ham)
    (integrablePiece (ha.trans ham) hmb)]
  unfold budget
  rw [← numLeft, ← numRight, mul_div_assoc, mul_div_assoc]
  exact add_le_add left right

private theorem integralToPower (n : ℕ) :
    (∫ t in 2..(2 : ℝ)^(n+1), weight t) ≤ ∑ k ∈ Finset.range n, budget k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ht : (2 : ℝ) ≤ 2^(n+1) := by
      rw [pow_succ']
      have : (1 : ℝ) ≤ 2^n := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      linarith
    have hnext : (2 : ℝ)^(n+1) ≤ (2 : ℝ)^(n+2) := by
      rw [show n+2 = n+1+1 by omega, pow_succ]
      nlinarith only [show 0 ≤ (2 : ℝ)^(n+1) by positivity]
    rw [Finset.sum_range_succ, ← intervalIntegral.integral_add_adjacent_intervals
      (integrablePiece le_rfl ht) (integrablePiece ht hnext)]
    exact add_le_add ih (dyadicBudget n)

private theorem cutoffLog : (21.09 : ℝ) ≤ Real.log (1447000000 : ℝ) := by
  have hp : (2 : ℝ)^213 ≤ (1447000000 : ℝ)^7 := by norm_num
  have hlog := Real.log_le_log (by positivity) hp
  rw [Real.log_pow, Real.log_pow] at hlog
  norm_num at hlog
  linarith only [hlog, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem cutoffIntegral : (∫ t in 2..1447000000, weight t) ≤ 4099000 := by
  have hl : (20.793 : ℝ) ≤ Real.log (1073741824 : ℝ) := by
    simpa using logPowerBelow 30
  have hp := integralToPower 29
  have hf := pieceBound (a := (1073741824 : ℝ)) (b := 1447000000) (l := 20.793)
    (by norm_num) (by norm_num) (by norm_num) hl
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (integrablePiece (a := (2 : ℝ)) (b := 1073741824) le_rfl (by norm_num))
    (integrablePiece (a := (1073741824 : ℝ)) (b := 1447000000) (by norm_num) (by norm_num))]
  refine (add_le_add ?_ hf).trans ?_
  · norm_num at hp
    exact hp
  · norm_num [budget, Finset.sum_range_succ]

private theorem countAtCutoff (n : ℕ) :
    (Nat.primeCounting n : ℝ) ≤ Chebyshev.theta n / Real.log (1447000000 : ℝ) +
      ∫ t in 2..1447000000, weight t := by
  let Y : ℕ := 1447000000
  let l := Real.log (Y : ℝ)
  let s := Nat.primesLE n
  let t := s.filter (· ≤ Y)
  have hl : 0 < l := lt_of_lt_of_le (by norm_num) cutoffLog
  have point (q : ℕ) (hq : q ∈ s) :
      (1 : ℝ) ≤ Real.log q / l + (if q ≤ Y then 1 - Real.log q / l else 0) := by
    split_ifs with hqY
    · linarith
    · simp only [add_zero, le_div_iff₀ hl, one_mul]
      exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_of_not_ge hqY)
  have hs := Finset.sum_le_sum point
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← Finset.sum_div] at hs
  change (s.card : ℝ) ≤ (∑ q ∈ Nat.primesLE n, Real.log q) / l +
    ∑ q ∈ t, (1 - Real.log q/l) at hs
  rw [← Chebyshev.theta_eq_sum_primesLE_log, Nat.primesLE_card_eq_primeCounting] at hs
  have ht : t ⊆ Nat.primesLE Y := by
    intro q hq
    exact Nat.mem_primesLE.mpr ⟨(Finset.mem_filter.mp hq).2,
      (Nat.mem_primesLE.mp (Finset.mem_filter.mp hq).1).2⟩
  have hsums := Finset.sum_le_sum_of_subset_of_nonneg ht
    (f := fun q : ℕ => (1 : ℝ) - Real.log q/l) (by
      intro q hq _
      have hlog := Real.log_le_log (by exact_mod_cast (Nat.mem_primesLE.mp hq).2.pos)
        (by exact_mod_cast (Nat.mem_primesLE.mp hq).1 : (q : ℝ) ≤ Y)
      simpa [sub_nonneg, div_le_iff₀ hl, one_mul, l] using hlog)
  have hident : (∑ q ∈ Nat.primesLE Y, (1 - Real.log q/l : ℝ)) =
      ∫ t in 2..(Y : ℝ), weight t := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      Nat.primesLE_card_eq_primeCounting, ← Finset.sum_div, ← Chebyshev.theta_eq_sum_primesLE_log]
    have h := Chebyshev.primeCounting_eq_theta_div_log_add_integral (x := (Y : ℝ)) (by norm_num [Y])
    rw [Nat.floor_natCast] at h
    change (Nat.primeCounting Y : ℝ) - Chebyshev.theta Y / l = _
    linarith only [h]
  rw [hident] at hsums
  exact hs.trans (add_le_add_left hsums _)

/-- A linear envelope at all heights, obtained by integrating the theta bound. -/
theorem prime_count_nineteen (n : ℕ) : 19 * Nat.count Nat.Prime n ≤ n + 19 * 4100000 := by
  have hcount : (Nat.count Nat.Prime n : ℝ) ≤ Nat.primeCounting n := by
    exact_mod_cast Nat.count_monotone Nat.Prime (Nat.le_succ n)
  have h := hcount.trans (countAtCutoff n)
  have hlog : 0 < Real.log (1447000000 : ℝ) := by linarith only [cutoffLog]
  have hdiv : Chebyshev.theta n / Real.log (1447000000 : ℝ) ≤
      (1.11 * (n : ℝ) + 5000) / 21.09 :=
    (div_le_div_of_nonneg_right (thetaLinearNat n) hlog.le).trans
      (div_le_div_of_nonneg_left (by positivity) (by norm_num) cutoffLog)
  have hfinal : (19 : ℝ) * Nat.count Nat.Prime n ≤ n + 19 * 4100000 := by
    linarith only [h, hdiv, cutoffIntegral]
  exact_mod_cast hfinal

#print axioms prime_count_nineteen

end OMA.S_mo_212985.FourRanks
