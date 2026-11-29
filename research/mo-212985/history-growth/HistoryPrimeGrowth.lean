import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic

open scoped BigOperators

namespace HistoryPrimeGrowth

def primeMass (n : ℕ) : ℕ := ∑ q ∈ Nat.primesLE n, q

private theorem card_sq_le_twice_sum_add_card (s : Finset ℕ) :
    (s.card : ℝ) ^ 2 ≤ 2 * (∑ q ∈ s, (q : ℝ)) + s.card := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    have ha : a ∉ s := fun hm => (lt_irrefl a) (hlt a hm)
    have hcard : s.card ≤ a := by
      simpa using Finset.card_le_card
        (show s ⊆ Finset.range a from fun q hq => Finset.mem_range.mpr (hlt q hq))
    have hcard' : (s.card : ℝ) ≤ a := by exact_mod_cast hcard
    rw [Finset.card_insert_of_notMem ha, Finset.sum_insert ha, Nat.cast_add, Nat.cast_one]
    nlinarith

/-- Chebyshev's lower bound with a concrete fourth-root estimate for the logarithm. -/
private theorem primeCounting_lower_fourth_root (n : ℕ) (hn : 400000000 ≤ n) :
    3 * (√(√(n : ℝ))) ^ 3 ≤ (Nat.primeCounting n : ℝ) := by
  let x : ℝ := n
  let v : ℝ := √(√x)
  let k : ℝ := Nat.primeCounting n
  change 3 * v ^ 3 ≤ k
  have hx : (400000000 : ℝ) ≤ x := by
    change (400000000 : ℝ) ≤ (n : ℝ)
    exact_mod_cast hn
  have hx0 : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  have hv0 : 0 < v := by positivity
  have hv4 : v ^ 4 = x := by
    change (√(√x)) ^ 4 = x
    calc
      (√(√x)) ^ 4 = ((√(√x)) ^ 2) ^ 2 := by ring
      _ = x := by rw [Real.sq_sqrt (Real.sqrt_nonneg x), Real.sq_sqrt hx0.le]
  have hv128 : 128 ≤ v := by
    apply le_of_pow_le_pow_left₀ (n := 4) (by norm_num) hv0.le
    rw [hv4]
    exact (by norm_num : (128 : ℝ) ^ 4 ≤ 400000000) |>.trans hx
  have hlog2lo : (2 : ℝ) / 3 ≤ Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hlog2hi : Real.log 2 ≤ (7 : ℝ) / 10 := by
    linarith [Real.log_two_lt_d9]
  have hlog128 : Real.log (128 : ℝ) ≤ (49 : ℝ) / 10 := by
    rw [show (128 : ℝ) = 2 ^ (7 : ℕ) by norm_num, Real.log_pow]
    norm_num
    linarith
  have hlog16 : Real.log (16 : ℝ) ≤ (28 : ℝ) / 10 := by
    rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]
    norm_num
    linarith
  have hlogv : Real.log v ≤ v / 24 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < v / 128 by positivity)
    rw [Real.log_div hv0.ne' (by norm_num)] at h
    linarith
  have hlogx : Real.log x ≤ v / 6 := by
    rw [← hv4, Real.log_pow]
    norm_num
    linarith
  have hlogSucc : Real.log (x + 1) ≤ x / 6 := by
    have hxSucc : 0 < x + 1 := by positivity
    have h := Real.log_le_sub_one_of_pos (show 0 < (x + 1) / 16 by positivity)
    rw [Real.log_div hxSucc.ne' (by norm_num)] at h
    linarith
  have hnum : x / 2 ≤ x * Real.log 2 - Real.log (x + 1) := by
    linarith [mul_le_mul_of_nonneg_left hlog2lo hx0.le]
  have hCheb : (x * Real.log 2 - Real.log (x + 1)) / Real.log x ≤ k :=
    Chebyshev.pi_ge n
  have hk : 0 ≤ k := by positivity
  have hmain : x / 2 ≤ k * (v / 6) :=
    hnum.trans (((div_le_iff₀ (Real.log_pos hx1)).mp hCheb).trans
      (mul_le_mul_of_nonneg_left hlogx hk))
  apply le_of_mul_le_mul_right _ hv0
  rw [← hv4] at hmain
  linarith [show (3 * v ^ 3) * v = 3 * v ^ 4 by ring]

/-- For every integer cutoff from four hundred million, the preceding prime mass
dominates the cubic threshold in the two-step discriminant argument. -/
theorem primeMass_sub_three_mul_sq (n : ℕ) (hn : 400000000 ≤ n) :
    32 * n ^ 3 ≤ (8 * (primeMass n - 3 * n) + 1) ^ 2 := by
  let v : ℝ := √(√(n : ℝ))
  let k : ℝ := Nat.primeCounting n
  let m : ℝ := primeMass n
  have hn' : (400000000 : ℝ) ≤ n := by exact_mod_cast hn
  have hv0 : 0 ≤ v := Real.sqrt_nonneg _
  have hv4 : v ^ 4 = (n : ℝ) := by
    change (√(√(n : ℝ))) ^ 4 = (n : ℝ)
    calc
      (√(√(n : ℝ))) ^ 4 = ((√(√(n : ℝ))) ^ 2) ^ 2 := by ring
      _ = (n : ℝ) := by rw [Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
  have hv128 : 128 ≤ v := by
    apply le_of_pow_le_pow_left₀ (n := 4) (by norm_num) hv0
    rw [hv4]
    exact (by norm_num : (128 : ℝ) ^ 4 ≤ 400000000) |>.trans hn'
  have hklo : 3 * v ^ 3 ≤ k := primeCounting_lower_fourth_root n hn
  have hv3 : 1 ≤ v ^ 3 := by
    exact (by norm_num : (1 : ℝ) ^ 3 = 1) ▸ pow_le_pow_left₀ (by norm_num) (by linarith) 3
  have hk2 : 2 ≤ k := by linarith
  have hmass : k ^ 2 ≤ 2 * m + k := by
    have h := card_sq_le_twice_sum_add_card (Nat.primesLE n)
    rw [Nat.primesLE_card_eq_primeCounting] at h
    simpa only [k, m, primeMass, Nat.cast_sum] using h
  have hmass4 : k ^ 2 ≤ 4 * m := by nlinarith [mul_nonneg (by linarith : 0 ≤ k - 2) (by linarith : 0 ≤ k)]
  have hklower : 9 * v ^ 6 ≤ k ^ 2 := by
    calc
      9 * v ^ 6 = (3 * v ^ 3) ^ 2 := by ring
      _ ≤ k ^ 2 := pow_le_pow_left₀ (by positivity) hklo 2
  have hv6lo : 2 * v ^ 6 ≤ m := by nlinarith [show 0 ≤ v ^ 6 by positivity]
  have hv2lo : 3 ≤ v ^ 2 := by nlinarith [sq_nonneg (v - 128)]
  have hv46 : 3 * (n : ℝ) ≤ v ^ 6 := by
    rw [← hv4]
    calc
      3 * v ^ 4 ≤ (v ^ 2) * v ^ 4 := mul_le_mul_of_nonneg_right hv2lo (by positivity)
      _ = v ^ 6 := by ring
  have hsubtract : 3 * n ≤ primeMass n := by
    have : 3 * (n : ℝ) ≤ m := by linarith
    change 3 * (n : ℝ) ≤ (primeMass n : ℝ) at this
    exact_mod_cast this
  have hstep : 8 * v ^ 6 ≤ 8 * (m - 3 * (n : ℝ)) + 1 := by linarith
  have hsq := pow_le_pow_left₀ (show 0 ≤ 8 * v ^ 6 by positivity) hstep 2
  have hresult : (32 : ℝ) * (n : ℝ) ^ 3 ≤ (8 * (m - 3 * (n : ℝ)) + 1) ^ 2 := by
    calc
      32 * (n : ℝ) ^ 3 = 32 * v ^ 12 := by rw [← hv4]; ring
      _ ≤ 64 * v ^ 12 := by linarith [show 0 ≤ v ^ 12 by positivity]
      _ = (8 * v ^ 6) ^ 2 := by ring
      _ ≤ _ := hsq
  exact_mod_cast (show (32 : ℝ) * (n : ℝ) ^ 3 ≤
    (8 * ((primeMass n - 3 * n : ℕ) : ℝ) + 1) ^ 2 by
      rw [Nat.cast_sub hsubtract, Nat.cast_mul, Nat.cast_ofNat]
      exact hresult)

end HistoryPrimeGrowth
