import FourRanksTheta

namespace OMA.S_mo_212985.FourRanks

open Finset Real

private theorem theta_linear (n : ℕ) :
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

private theorem theta_in_log_two_units (n : ℕ) :
    Chebyshev.theta n ≤ ((1.602 : ℝ) * n + 7214) * Real.log 2 := by
  have h := theta_linear n
  have hl := Real.log_two_gt_d9
  have hcoef : (1.11 : ℝ) ≤ 1.602 * Real.log 2 := by linarith
  have hc := mul_le_mul_of_nonneg_right hcoef (show (0 : ℝ) ≤ n by positivity)
  linarith only [h, hc, hl]

private theorem prime_count_step (x m : ℕ) :
    1000 * m * Nat.primeCounting x ≤ 1602 * x + 7214000 +
      1000 * m * Nat.primeCounting (2 ^ m) := by
  let s := Nat.primesLE x
  let t := s.filter (fun p => p ≤ 2 ^ m)
  have point (p : ℕ) (hp : p ∈ s) :
      (m : ℝ) * Real.log 2 ≤ Real.log p +
        (if p ≤ 2 ^ m then (m : ℝ) * Real.log 2 else 0) := by
    split_ifs with hm
    · linarith [Real.log_natCast_nonneg p]
    · have hp' : (2 : ℝ) ^ m ≤ p := by exact_mod_cast (Nat.le_of_not_ge hm)
      have h := Real.log_le_log (by positivity) hp'
      rw [Real.log_pow] at h
      linarith
  have hsum := Finset.sum_le_sum point
  rw [Finset.sum_add_distrib, ← Finset.sum_filter] at hsum
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum
  change (s.card : ℝ) * ((m : ℝ) * Real.log 2) ≤
    (∑ p ∈ Nat.primesLE x, Real.log p) + (t.card : ℝ) * ((m : ℝ) * Real.log 2) at hsum
  rw [← Chebyshev.theta_eq_sum_primesLE_log] at hsum
  have ht : t.card ≤ Nat.primeCounting (2 ^ m) := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact Finset.card_le_card fun p hp =>
      Nat.mem_primesLE.mpr ⟨(Finset.mem_filter.mp hp).2,
        (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2⟩
  have ht' : (t.card : ℝ) ≤ Nat.primeCounting (2 ^ m) := by exact_mod_cast ht
  have hmul := mul_le_mul_of_nonneg_right ht'
    (show 0 ≤ (m : ℝ) * Real.log 2 by positivity)
  have hs : s.card = Nat.primeCounting x := Nat.primesLE_card_eq_primeCounting x
  rw [hs] at hsum
  have main : ((Nat.primeCounting x : ℝ) * m) * Real.log 2 ≤
      ((1.602 : ℝ) * x + 7214 + m * (Nat.primeCounting (2 ^ m) : ℝ)) * Real.log 2 := by
    linarith only [hsum, hmul, theta_in_log_two_units x]
  have result := (mul_le_mul_iff_left₀ (by positivity : 0 < Real.log 2)).mp main
  have rational : (1000 : ℝ) * m * (Nat.primeCounting x : ℝ) ≤
      1602 * x + 7214000 + 1000 * m * (Nat.primeCounting (2 ^ m) : ℝ) := by
    linarith only [result]
  exact_mod_cast rational

/-- Each row stores a count bound and its splitting exponent. The trivial rows use zero. -/
private def dyadicRows : Array (ℕ × ℕ) :=
  #[(2, 0), (3, 0), (5, 0), (9, 0), (17, 0),
    (33, 0), (65, 0), (129, 0), (257, 0), (513, 0),
    (1025, 0), (1568, 8), (1978, 8), (2772, 9), (4230, 9),
    (6953, 12), (11328, 12), (19479, 13), (34742, 14), (63427, 15),
    (116767, 16), (217529, 17), (408435, 18), (771098, 19), (1460982, 20),
    (2777596, 21), (5295508, 22), (10119968, 23), (19379349, 24), (37180572, 25)]

private def countAtPowerOfTwo (k : ℕ) : ℕ := (dyadicRows[k]!).1

private def splittingExponent (k : ℕ) : ℕ := (dyadicRows[k]!).2

private theorem checked_dyadic_rows :
    ∀ k : Fin 30, 2 ^ k.val + 1 ≤ countAtPowerOfTwo k.val ∨
      let m := splittingExponent k.val
      m < k.val ∧
        1602 * 2 ^ k.val + 7214000 + 1000 * m * countAtPowerOfTwo m <
          1000 * m * (countAtPowerOfTwo k.val + 1) := by decide

private theorem prime_count_at_power_of_two (k : ℕ) (hk : k ≤ 29) :
    Nat.primeCounting (2 ^ k) ≤ countAtPowerOfTwo k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases checked_dyadic_rows ⟨k, by omega⟩ with trivial | ⟨hlt, hrow⟩
    · exact (Nat.count_le Nat.Prime).trans trivial
    · let m := splittingExponent k
      have hmk : m < k := hlt
      have hcut := ih m hmk (hmk.le.trans hk)
      have hcount := (prime_count_step (2 ^ k) m).trans
        (Nat.add_le_add_left (Nat.mul_le_mul_left (1000 * m) hcut) _)
      exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left (hcount.trans_lt hrow))

private theorem dyadic_correction (p k : ℕ) :
    (k : ℝ) * Real.log 2 ≤ Real.log p +
      ∑ m ∈ Finset.range k, (if p ≤ 2 ^ (m + 1) then Real.log 2 else 0) := by
  induction k with
  | zero => simpa using Real.log_natCast_nonneg p
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    by_cases h : p ≤ 2 ^ (k + 1)
    · rw [if_pos h]
      linarith only [ih]
    · rw [if_neg h, add_zero]
      have hp' : (2 : ℝ) ^ (k + 1) ≤ p := by exact_mod_cast Nat.le_of_not_ge h
      have hl := Real.log_le_log (by positivity) hp'
      rw [Real.log_pow, Nat.cast_succ] at hl
      have hsum : 0 ≤ ∑ m ∈ Finset.range k,
          (if p ≤ 2 ^ (m + 1) then Real.log 2 else 0) :=
        Finset.sum_nonneg fun m _ => by split_ifs <;> positivity
      linarith only [hl, hsum]

/-- At all heights, there are at most `x / 18 + 2690000` primes below `x`. -/
theorem prime_count_eighteen (x : ℕ) : 18 * Nat.count Nat.Prime x ≤ x + 18 * 2690000 := by
  let s := Nat.primesLE x
  have hpoint (p : ℕ) (_hp : p ∈ s) :=
    dyadic_correction p 29
  have hsum := Finset.sum_le_sum hpoint
  rw [Finset.sum_add_distrib, Finset.sum_comm] at hsum
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum
  change (s.card : ℝ) * (29 * Real.log 2) ≤
      (∑ p ∈ Nat.primesLE x, Real.log p) +
        ∑ m ∈ Finset.range 29, ∑ p ∈ s, (if p ≤ 2 ^ (m + 1) then Real.log 2 else 0) at hsum
  rw [← Chebyshev.theta_eq_sum_primesLE_log] at hsum
  have hb : (∑ m ∈ Finset.range 29, ∑ p ∈ s,
      (if p ≤ 2 ^ (m + 1) then Real.log 2 else 0)) ≤
      (∑ m ∈ Finset.range 29, (countAtPowerOfTwo (m + 1) : ℝ)) * Real.log 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun m hm => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hc : (s.filter (fun p => p ≤ 2 ^ (m + 1))).card ≤ Nat.primeCounting (2 ^ (m + 1)) := by
      rw [← Nat.primesLE_card_eq_primeCounting]
      exact Finset.card_le_card fun p hp =>
        Nat.mem_primesLE.mpr ⟨(Finset.mem_filter.mp hp).2,
          (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2⟩
    exact_mod_cast hc.trans (prime_count_at_power_of_two (m + 1)
      (Nat.succ_le_of_lt (Finset.mem_range.mp hm)))
  have total : (∑ m ∈ Finset.range 29, countAtPowerOfTwo (m + 1)) = 77876337 := by decide
  have ht : (∑ m ∈ Finset.range 29, (countAtPowerOfTwo (m + 1) : ℝ)) = 77876337 := by
    exact_mod_cast total
  rw [ht] at hb
  have main : (29 * (s.card : ℝ)) * Real.log 2 ≤
      ((1.602 : ℝ) * x + 7214 + 77876337) * Real.log 2 := by
    linarith only [hsum, hb, theta_in_log_two_units x]
  have hm := (mul_le_mul_iff_left₀ (by positivity : 0 < Real.log 2)).mp main
  have hc : Nat.count Nat.Prime x ≤ s.card := by
    change Nat.count Nat.Prime x ≤ (Nat.primesLE x).card
    rw [Nat.primesLE_card_eq_primeCounting]
    exact Nat.count_monotone Nat.Prime (Nat.le_succ x)
  have hc' : (Nat.count Nat.Prime x : ℝ) ≤ s.card := by exact_mod_cast hc
  have h : (18 : ℝ) * (Nat.count Nat.Prime x : ℝ) ≤ x + 18 * 2690000 := by
    linarith only [hm, hc', show (0 : ℝ) ≤ x by positivity]
  exact_mod_cast h

#print axioms prime_count_eighteen

end OMA.S_mo_212985.FourRanks
