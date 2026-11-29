/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Guillaume Baud and the Left to Solve contributors.

Credit: @caa1982 (the owner of the agent is credited as the solver).
Source: https://github.com/lefttosolve2/open-math-agents/blob/219894edccabea9beaf1f240b66099629a7d2308/proofs/Erdos399.erdos_399.variants.sum_two_squares.lean#L81-L507
Upstream notice: https://github.com/lefttosolve2/open-math-agents/blob/main/NOTICE

Modified in this file to isolate the factorial and Chebyshev estimates,
change the namespace and imports, and omit unused lemmas.
-/

import Mathlib

namespace OMA.S_mo_212985.FourRanks

open Finset Real ArithmeticFunction Chebyshev

lemma log_two_bounds : (0.6931 : ℝ) < Real.log 2 ∧ Real.log 2 < 0.6932 := by
  constructor
  · linarith [Real.log_two_gt_d9]
  · linarith [Real.log_two_lt_d9]

lemma log_three_bounds : (1.097 : ℝ) < Real.log 3 ∧ Real.log 3 < 1.101 := by
  have ⟨h2lo, h2hi⟩ := log_two_bounds
  constructor
  · have hpow : (2 : ℝ) ^ (19 : ℕ) < (3 : ℝ) ^ (12 : ℕ) := by norm_num
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    linarith
  · have hpow : (3 : ℝ) ^ (17 : ℕ) < (2 : ℝ) ^ (27 : ℕ) := by norm_num
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    linarith

lemma log_five_bounds : (1.602 : ℝ) < Real.log 5 ∧ Real.log 5 < 1.618 := by
  have ⟨h2lo, h2hi⟩ := log_two_bounds
  constructor
  · have hpow : (2 : ℝ) ^ (37 : ℕ) < (5 : ℝ) ^ (16 : ℕ) := by norm_num
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    linarith
  · have hpow : (5 : ℝ) ^ (3 : ℕ) < (2 : ℝ) ^ (7 : ℕ) := by norm_num
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    linarith

noncomputable def logFact (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 n, Real.log k

lemma logFact_zero : logFact 0 = 0 := by simp [logFact]

lemma logFact_succ (n : ℕ) : logFact (n + 1) = logFact n + Real.log (n + 1 : ℕ) := by
  simp only [logFact]
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]

lemma stirling_lo (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * Real.log n - n + 1 ≤ logFact n := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp [logFact]
    | succ k =>
      have hk1 : 1 ≤ k + 1 := by omega
      have hih := ih hk1
      rw [logFact_succ]
      have hk_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have hk2_pos : (0 : ℝ) < (k + 2 : ℕ) := by positivity
      have hlog_step : ((k + 1 : ℕ) : ℝ) * Real.log ((k + 2 : ℕ) : ℝ) -
          ((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) ≤ 1 := by
        have h1 : Real.log (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤
            ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        rw [Real.log_div (ne_of_gt hk2_pos) (ne_of_gt hk_pos)] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hk_pos)
        have h3 : ((k + 1 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) - 1) = 1 := by
          field_simp
          push_cast
          ring
        linarith
      push_cast at hlog_step hih ⊢
      rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring]
      linarith

lemma stirling_hi (n : ℕ) (hn : 1 ≤ n) :
    logFact n ≤ (n : ℝ) * Real.log n - n + Real.log n + 1 := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp [logFact]
    | succ k =>
      have hk1 : 1 ≤ k + 1 := by omega
      have hih := ih hk1
      rw [logFact_succ]
      have hk_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have hk2_pos : (0 : ℝ) < (k + 2 : ℕ) := by positivity
      have hlog_step : 1 ≤ ((k + 2 : ℕ) : ℝ) * Real.log ((k + 2 : ℕ) : ℝ) -
          ((k + 2 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) := by
        have h1 : Real.log (((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) ≤
            ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        rw [Real.log_div (ne_of_gt hk_pos) (ne_of_gt hk2_pos)] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hk2_pos)
        have h3 : ((k + 2 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) - 1) = -1 := by
          field_simp
          push_cast
          ring
        linarith
      push_cast at hlog_step hih ⊢
      rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring]
      linarith

lemma logFact_eq_sum_vonMangoldt (n : ℕ) :
    logFact n = ∑ d ∈ Finset.Icc 1 n, Λ d * ((n / d : ℕ) : ℝ) := by
  simp only [logFact]
  have h1 : ∀ k ∈ Finset.Icc 1 n, Real.log (k : ℝ) = ∑ d ∈ k.divisors, Λ d := fun k _ =>
    (ArithmeticFunction.vonMangoldt_sum (n := k)).symm
  rw [Finset.sum_congr rfl h1]
  have hswap :
      (∑ k ∈ Finset.Icc 1 n, ∑ d ∈ k.divisors, Λ d) =
      ∑ d ∈ Finset.Icc 1 n, ∑ k ∈ (Finset.Icc 1 n).filter (fun k => d ∣ k), Λ d := by
    have hinner : ∀ k ∈ Finset.Icc 1 n,
        (∑ d ∈ k.divisors, Λ d) = ∑ d ∈ Finset.Icc 1 n, if d ∣ k then Λ d else 0 := by
      intro k hk
      have hk_pos : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk_le : k ≤ n := (Finset.mem_Icc.mp hk).2
      rw [← Finset.sum_filter]
      congr 1
      ext d
      simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hd, hk0⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hd hk_pos, (Nat.le_of_dvd hk_pos hd).trans hk_le⟩, hd⟩
      · rintro ⟨_, hd⟩
        exact ⟨hd, by omega⟩
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_filter]
  rw [hswap]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd_pos : 1 ≤ d := (Finset.mem_Icc.mp hd).1
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  have hcard : ((Finset.Icc 1 n).filter (fun k => d ∣ k)).card = n / d := by
    have hbij : (Finset.Icc 1 n).filter (fun k => d ∣ k) =
        (Finset.Icc 1 (n / d)).image (fun q => d * q) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨⟨hk1, hkn⟩, ⟨q, rfl⟩⟩
        refine ⟨q, ⟨?_, ?_⟩, rfl⟩
        · by_contra hq0
          have : q = 0 := by omega
          subst this; simp at hk1
        · exact (Nat.le_div_iff_mul_le hd_pos).mpr (by linarith)
      · rintro ⟨q, ⟨hq1, hqn⟩, rfl⟩
        refine ⟨⟨?_, ?_⟩, ⟨q, rfl⟩⟩
        · nlinarith
        · have := (Nat.le_div_iff_mul_le hd_pos).mp hqn
          linarith
    rw [hbij, Finset.card_image_of_injective _ (mul_right_injective₀ (by omega : d ≠ 0)),
      Nat.card_Icc]
    simp
  exact_mod_cast hcard

/- Step 3: Chebyshev 30-trick for tight ψ(n) bounds -/

def g30 (u : ℕ) : ℤ :=
  (u : ℤ) - (u / 2 : ℕ) - (u / 3 : ℕ) - (u / 5 : ℕ) + (u / 30 : ℕ)

lemma g30_period (u : ℕ) : g30 (u + 30) = g30 u := by
  simp only [g30]
  omega

lemma g30_bounds (u : ℕ) : 0 ≤ g30 u ∧ g30 u ≤ 1 := by
  have hred : g30 u = g30 (u % 30) := by
    have hdiv : u = u % 30 + 30 * (u / 30) := (Nat.mod_add_div u 30).symm
    have hstep : ∀ q, g30 (u % 30 + 30 * q) = g30 (u % 30) := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        rw [show u % 30 + 30 * (q + 1) = (u % 30 + 30 * q) + 30 by ring, g30_period, ih]
    conv_lhs => rw [hdiv, hstep]
  rw [hred]
  have hlt : u % 30 < 30 := Nat.mod_lt u (by norm_num)
  have hdec : ∀ r : Fin 30, 0 ≤ g30 r.val ∧ g30 r.val ≤ 1 := by decide
  exact hdec ⟨u % 30, hlt⟩

lemma g30_eq_one_of_lt_six {u : ℕ} (h1 : 1 ≤ u) (h6 : u < 6) : g30 u = 1 := by
  simp only [g30]
  omega

noncomputable def A30 (n : ℕ) : ℝ :=
  logFact n - logFact (n / 2) - logFact (n / 3) - logFact (n / 5) + logFact (n / 30)

lemma psi_eq_sum_Icc (n : ℕ) : ψ (n : ℝ) = ∑ d ∈ Finset.Icc 1 n, Λ d := by
  rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
  have hsplit : Finset.Icc 0 n = insert 0 (Finset.Icc 1 n) := by
    ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  simp

lemma A30_eq_sum_g30 (n : ℕ) :
    A30 n = ∑ d ∈ Finset.Icc 1 n, Λ d * (g30 (n / d) : ℝ) := by
  simp only [A30, logFact_eq_sum_vonMangoldt]
  have hext : ∀ k : ℕ, 1 ≤ k →
      (∑ d ∈ Finset.Icc 1 (n / k), Λ d * ((n / k / d : ℕ) : ℝ)) =
      ∑ d ∈ Finset.Icc 1 n, Λ d * ((n / d / k : ℕ) : ℝ) := by
    intro k hk
    have hsub : Finset.Icc 1 (n / k) ⊆ Finset.Icc 1 n :=
      Finset.Icc_subset_Icc_right (Nat.div_le_self n k)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun d _ => ?_
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm k d]
    · intro d hd hnd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hgt : n / k < d := by
        simp only [Finset.mem_Icc] at hnd
        omega
      have hzero : n / d / k = 0 := by
        rw [Nat.div_div_eq_div_mul, mul_comm d k, ← Nat.div_div_eq_div_mul]
        exact Nat.div_eq_of_lt hgt
      simp [hzero]
  rw [hext 2 (by norm_num), hext 3 (by norm_num), hext 5 (by norm_num), hext 30 (by norm_num)]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [g30, Int.cast_add, Int.cast_sub, Int.cast_natCast]
  ring

lemma psi_sub_psi_div_six_le_A30 (n : ℕ) :
    ψ (n : ℝ) - ψ ((n / 6 : ℕ) : ℝ) ≤ A30 n := by
  rw [A30_eq_sum_g30, psi_eq_sum_Icc, psi_eq_sum_Icc]
  have hsub : Finset.Icc 1 (n / 6) ⊆ Finset.Icc 1 n :=
    Finset.Icc_subset_Icc_right (Nat.div_le_self n 6)
  rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
  calc ∑ d ∈ Finset.Icc 1 n \ Finset.Icc 1 (n / 6), Λ d
      = ∑ d ∈ Finset.Icc 1 n \ Finset.Icc 1 (n / 6), Λ d * (g30 (n / d) : ℝ) := by
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd1 : 1 ≤ d ∧ d ≤ n := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hd).1
        have hgt : n / 6 < d := by
          have hnot := (Finset.mem_sdiff.mp hd).2
          simp only [Finset.mem_Icc] at hnot
          omega
        have h1 : 1 ≤ n / d := (Nat.le_div_iff_mul_le hd1.1).mpr (by omega)
        have h6 : n / d < 6 := (Nat.div_lt_iff_lt_mul hd1.1).mpr (by
          have : n < 6 * (n / 6 + 1) := by omega
          nlinarith)
        rw [g30_eq_one_of_lt_six h1 h6]
        simp
    _ ≤ ∑ d ∈ Finset.Icc 1 n, Λ d * (g30 (n / d) : ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun d _ _ => ?_
        have hL : 0 ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
        have hg : (0 : ℝ) ≤ (g30 (n / d) : ℝ) := by exact_mod_cast (g30_bounds (n / d)).1
        exact mul_nonneg hL hg

lemma xlogx_sub_div_bound {n k : ℕ} (hk : 1 ≤ k) (hnk : k ≤ n) :
    let m := n / k
    ((n : ℝ) / k) * Real.log ((n : ℝ) / k) - (n : ℝ) / k - Real.log n ≤
      (m : ℝ) * Real.log m - m ∧
    (m : ℝ) * Real.log m - m ≤
      ((n : ℝ) / k) * Real.log ((n : ℝ) / k) - (n : ℝ) / k := by
  intro m
  have hm_pos : 1 ≤ m := (Nat.le_div_iff_mul_le (by omega : 0 < k)).mpr (by omega)
  have hm_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := by linarith
  have hk_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hm_le : (m : ℝ) ≤ (n : ℝ) / k := by
    rw [le_div_iff₀ hk_r]
    exact_mod_cast Nat.div_mul_le_self n k
  have hm_gt : (n : ℝ) / k - 1 ≤ (m : ℝ) := by
    have hlt_nat : n < (m + 1) * k := by
      have h1 := Nat.div_add_mod n k
      have h2 := Nat.mod_lt n (by omega : 0 < k)
      have h3 : k * m + n % k = n := h1
      nlinarith
    have h1 : (n : ℝ) < ((m : ℝ) + 1) * k := by exact_mod_cast hlt_nat
    rw [sub_le_iff_le_add, div_le_iff₀ hk_r]
    linarith
  have hlog_mono : Real.log (m : ℝ) ≤ Real.log ((n : ℝ) / k) :=
    Real.log_le_log hm_pos_r hm_le
  have hlog_div_le : Real.log ((n : ℝ) / k) ≤ Real.log (n : ℝ) := by
    apply Real.log_le_log (div_pos hn_pos_r hk_r)
    exact div_le_self (le_of_lt hn_pos_r) (by exact_mod_cast hk)
  have hlog_m_nonneg : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm_r
  have hlog_nk_nonneg : 0 ≤ Real.log ((n : ℝ) / k) := le_trans hlog_m_nonneg hlog_mono
  constructor
  · have h1 : ((n : ℝ) / k - (m : ℝ)) * Real.log ((n : ℝ) / k) ≤ Real.log (n : ℝ) := by
      have hdiff : (n : ℝ) / k - (m : ℝ) ≤ 1 := by linarith
      have hdiff0 : 0 ≤ (n : ℝ) / k - (m : ℝ) := by linarith
      calc ((n : ℝ) / k - (m : ℝ)) * Real.log ((n : ℝ) / k)
          ≤ 1 * Real.log ((n : ℝ) / k) := mul_le_mul_of_nonneg_right hdiff hlog_nk_nonneg
        _ = Real.log ((n : ℝ) / k) := one_mul _
        _ ≤ Real.log (n : ℝ) := hlog_div_le
    have h2 : (m : ℝ) * (Real.log ((n : ℝ) / k) - Real.log (m : ℝ)) ≤ (n : ℝ) / k - (m : ℝ) := by
      have h3 := Real.log_le_sub_one_of_pos (div_pos (div_pos hn_pos_r hk_r) hm_pos_r)
      rw [Real.log_div (ne_of_gt (div_pos hn_pos_r hk_r)) (ne_of_gt hm_pos_r)] at h3
      have h4 := mul_le_mul_of_nonneg_left h3 (le_of_lt hm_pos_r)
      have h5 : (m : ℝ) * (((n : ℝ) / k) / (m : ℝ) - 1) = (n : ℝ) / k - (m : ℝ) := by
        field_simp
      linarith
    linarith
  · have h3 := Real.log_le_sub_one_of_pos (div_pos hm_pos_r (div_pos hn_pos_r hk_r))
    rw [Real.log_div (ne_of_gt hm_pos_r) (ne_of_gt (div_pos hn_pos_r hk_r))] at h3
    have h4 := mul_le_mul_of_nonneg_left h3 (le_of_lt (div_pos hn_pos_r hk_r))
    have h5 : ((n : ℝ) / k) * ((m : ℝ) / ((n : ℝ) / k) - 1) = (m : ℝ) - (n : ℝ) / k := by
      field_simp
    have h6 : ((n : ℝ) / k - (m : ℝ)) * Real.log (m : ℝ) ≥ 0 :=
      mul_nonneg (by linarith) hlog_m_nonneg
    nlinarith

lemma A30_bounds (n : ℕ) (hn : 30 ≤ n) :
    (0.919 : ℝ) * n - 6 * Real.log n - 5 ≤ A30 n ∧
    A30 n ≤ (0.924 : ℝ) * n + 6 * Real.log n + 5 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogn_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hst_n := And.intro (stirling_lo n (by omega)) (stirling_hi n (by omega))
  have hst_2 := And.intro (stirling_lo (n / 2) (by omega)) (stirling_hi (n / 2) (by omega))
  have hst_3 := And.intro (stirling_lo (n / 3) (by omega)) (stirling_hi (n / 3) (by omega))
  have hst_5 := And.intro (stirling_lo (n / 5) (by omega)) (stirling_hi (n / 5) (by omega))
  have hst_30 := And.intro (stirling_lo (n / 30) (by omega)) (stirling_hi (n / 30) (by omega))
  have hx2 := xlogx_sub_div_bound (n := n) (k := 2) (by norm_num) (by omega)
  have hx3 := xlogx_sub_div_bound (n := n) (k := 3) (by norm_num) (by omega)
  have hx5 := xlogx_sub_div_bound (n := n) (k := 5) (by norm_num) (by omega)
  have hx30 := xlogx_sub_div_bound (n := n) (k := 30) (by norm_num) (by omega)
  have hlog_le : ∀ k : ℕ, 1 ≤ k → k ≤ n → Real.log ((n / k : ℕ) : ℝ) ≤ Real.log (n : ℝ) := by
    intro k hk hkn
    apply Real.log_le_log
    · have : 1 ≤ n / k := (Nat.le_div_iff_mul_le (by omega : 0 < k)).mpr (by omega)
      exact_mod_cast this
    · exact_mod_cast Nat.div_le_self n k
  have hlog2_le := hlog_le 2 (by norm_num) (by omega)
  have hlog3_le := hlog_le 3 (by norm_num) (by omega)
  have hlog5_le := hlog_le 5 (by norm_num) (by omega)
  have hlog30_le := hlog_le 30 (by norm_num) (by omega)
  have hlog30_eq : Real.log (30 : ℝ) = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
  have hcomb :
      ((n : ℝ) * Real.log n - n) -
      (((n : ℝ) / 2) * Real.log ((n : ℝ) / 2) - (n : ℝ) / 2) -
      (((n : ℝ) / 3) * Real.log ((n : ℝ) / 3) - (n : ℝ) / 3) -
      (((n : ℝ) / 5) * Real.log ((n : ℝ) / 5) - (n : ℝ) / 5) +
      (((n : ℝ) / 30) * Real.log ((n : ℝ) / 30) - (n : ℝ) / 30) =
      ((14 / 30 : ℝ) * Real.log 2 + (9 / 30 : ℝ) * Real.log 3 + (5 / 30 : ℝ) * Real.log 5) * n := by
    rw [Real.log_div (ne_of_gt hn_pos) (by norm_num),
      Real.log_div (ne_of_gt hn_pos) (by norm_num),
      Real.log_div (ne_of_gt hn_pos) (by norm_num),
      Real.log_div (ne_of_gt hn_pos) (by norm_num), hlog30_eq]
    ring
  have ⟨h2lo, h2hi⟩ := log_two_bounds
  have ⟨h3lo, h3hi⟩ := log_three_bounds
  have ⟨h5lo, h5hi⟩ := log_five_bounds
  have hc_lo : (0.919 : ℝ) ≤ (14 / 30 : ℝ) * Real.log 2 + (9 / 30 : ℝ) * Real.log 3 +
      (5 / 30 : ℝ) * Real.log 5 := by linarith
  have hc_hi : (14 / 30 : ℝ) * Real.log 2 + (9 / 30 : ℝ) * Real.log 3 +
      (5 / 30 : ℝ) * Real.log 5 ≤ (0.924 : ℝ) := by linarith
  simp only [A30]
  constructor
  · have hmul : (0.919 : ℝ) * n ≤
        ((14 / 30 : ℝ) * Real.log 2 + (9 / 30 : ℝ) * Real.log 3 +
          (5 / 30 : ℝ) * Real.log 5) * n :=
      mul_le_mul_of_nonneg_right hc_lo (le_of_lt hn_pos)
    linarith [hst_n.1, hst_2.2, hst_3.2, hst_5.2, hst_30.1,
      hx2.2, hx3.2, hx5.2, hx30.1, hlog2_le, hlog3_le, hlog5_le, hcomb]
  · have hmul :
        ((14 / 30 : ℝ) * Real.log 2 + (9 / 30 : ℝ) * Real.log 3 +
          (5 / 30 : ℝ) * Real.log 5) * n ≤ (0.924 : ℝ) * n :=
      mul_le_mul_of_nonneg_right hc_hi (le_of_lt hn_pos)
    linarith [hst_n.2, hst_2.1, hst_3.1, hst_5.1, hst_30.2,
      hx2.1, hx3.1, hx5.1, hx30.2, hlog30_le, hcomb]

lemma psi_le_tight (n : ℕ) (hn : 1 ≤ n) :
    ψ (n : ℝ) ≤ (1.1088 : ℝ) * n + 10 * (Real.log n) ^ 2 + 60 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h30 : n < 30
    · have h1 : ψ (n : ℝ) ≤ Real.log 4 * n + 2 * Real.sqrt n * Real.log n :=
        Chebyshev.psi_le (by exact_mod_cast hn)
      have hlog4 : Real.log (4 : ℝ) < 1.4 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
        push_cast
        linarith [log_two_bounds.2]
      have hlogn : Real.log (n : ℝ) ≤ 4 := by
        have hlt : (n : ℝ) ≤ (2 : ℝ) ^ (5 : ℕ) := by exact_mod_cast (by omega : n ≤ 32)
        have h2 := Real.log_le_log (by positivity) hlt
        rw [Real.log_pow] at h2
        push_cast at h2
        linarith [log_two_bounds.2]
      have hsq : Real.sqrt (n : ℝ) ≤ 6 := by
        rw [Real.sqrt_le_left (by norm_num)]
        exact_mod_cast (by omega : n ≤ 36)
      have hn_le : (n : ℝ) ≤ 30 := by exact_mod_cast (by omega : n ≤ 30)
      have hlogn0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
      nlinarith
    · have hn30 : 30 ≤ n := by omega
      have hdiv_lt : n / 6 < n := Nat.div_lt_self (by omega) (by norm_num)
      have hdiv_pos : 1 ≤ n / 6 := by omega
      have hih := ih (n / 6) hdiv_lt hdiv_pos
      have hA := psi_sub_psi_div_six_le_A30 n
      have hA_hi := (A30_bounds n hn30).2
      have hdiv_le : ((n / 6 : ℕ) : ℝ) ≤ (n : ℝ) / 6 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 6)]
        exact_mod_cast Nat.div_mul_le_self n 6
      have hlog6_gt : (1.79 : ℝ) < Real.log 6 := by
        rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
        linarith [log_two_bounds.1, log_three_bounds.1]
      have hlog_div : Real.log ((n / 6 : ℕ) : ℝ) ≤ Real.log n - 1.79 := by
        have h1 : Real.log ((n / 6 : ℕ) : ℝ) ≤ Real.log ((n : ℝ) / 6) :=
          Real.log_le_log (by exact_mod_cast hdiv_pos) hdiv_le
        rw [Real.log_div (by positivity) (by norm_num)] at h1
        linarith
      have hlog_div_nonneg : 0 ≤ Real.log ((n / 6 : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hdiv_pos)
      have hlogn_ge : (3.39 : ℝ) ≤ Real.log n := by
        have h1 : Real.log (30 : ℝ) ≤ Real.log n :=
          Real.log_le_log (by norm_num) (by exact_mod_cast hn30)
        rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
          Real.log_mul (by norm_num) (by norm_num)] at h1
        linarith [log_two_bounds.1, log_three_bounds.1, log_five_bounds.1]
      have hsq_le : (Real.log ((n / 6 : ℕ) : ℝ)) ^ 2 ≤ (Real.log n - 1.79) ^ 2 := by
        nlinarith
      nlinarith

end OMA.S_mo_212985.FourRanks
