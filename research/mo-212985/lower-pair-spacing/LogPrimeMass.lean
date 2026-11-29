import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic

namespace LogPrimeMass

open Real
open scoped BigOperators

noncomputable def mass (n : ℕ) : ℝ := ∑ q ∈ n.primesLE, (q : ℝ)

private lemma log_four : log 4 = 2 * log 2 := by
  rw [show (4 : ℝ) = 2^2 by norm_num, log_pow]
  norm_num

private lemma upper_term {n q : ℕ} (hn : 4 ≤ n) (hq : q ∈ n.primesLE) :
    (q : ℝ) * log n ≤ n * log q := by
  have whole : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have lower := Nat.two_le_of_mem_primesLE hq
  have leN : (q : ℝ) ≤ n := by exact_mod_cast Nat.le_of_mem_primesLE hq
  have npos : 0 < (n : ℝ) := by linarith
  by_cases small : q = 2
  · subst q
    have mono := log_div_self_antitoneOn (show (4 : ℝ) ∈ Set.Ici (exp 1) from
      (by linarith [exp_one_lt_three] : exp 1 ≤ 4))
      (show (n : ℝ) ∈ Set.Ici (exp 1) from by change exp 1 ≤ n; linarith [exp_one_lt_three]) whole
    have := (div_le_div_iff₀ npos (by norm_num : (0:ℝ) < 4)).mp mono
    rw [log_four] at this
    push_cast
    nlinarith
  · have qlo : (3 : ℝ) ≤ q := by exact_mod_cast (by omega : 3 ≤ q)
    have m := log_div_self_antitoneOn (show (q : ℝ) ∈ Set.Ici (exp 1) from
      (by linarith [exp_one_lt_three] : exp 1 ≤ q))
      (show (n : ℝ) ∈ Set.Ici (exp 1) from by change exp 1 ≤ n; linarith [exp_one_lt_three]) leN
    have := (div_le_div_iff₀ npos (by linarith : (0 : ℝ) < q)).mp m
    linarith

/-- Explicit upper mass bound from the Chebyshev function. -/
theorem upper {n : ℕ} (hn : 4 ≤ n) : mass n * log n ≤ 1.39 * (n : ℝ)^2 := by
  have estimate : mass n * log n ≤ n * Chebyshev.theta n := by
    rw [mass, Chebyshev.theta_eq_sum_primesLE_log, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_le_sum fun q member => upper_term hn member
  have bound := mul_le_mul_of_nonneg_left (Chebyshev.theta_le_log4_mul_x (show 0 ≤ (n : ℝ) by positivity)) (show 0 ≤ (n : ℝ) by positivity)
  rw [log_four] at bound
  have : 2 * log 2 ≤ (1.39 : ℝ) := by linarith [log_two_lt_d9]
  nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg (n : ℝ))]

lemma log_bounds {x : ℝ} (big : 400000000 ≤ x) :
    19.4 ≤ log x ∧ log x ≤ 0.00105 * √x := by
  have low := log_le_log (by norm_num : 0 < (2 : ℝ)^28)
    ((by norm_num : (2 : ℝ)^28 ≤ 400000000).trans big)
  rw [log_pow] at low
  constructor
  · norm_num at low
    linarith [log_two_gt_d9]
  have e2 : exp 2 ≤ 400000000 := by
    rw [show (2 : ℝ) = 1+1 by norm_num, exp_add]
    nlinarith [sq_nonneg (exp 1), exp_one_lt_three, exp_pos 1,
      mul_self_lt_mul_self (exp_pos 1).le exp_one_lt_three]
  have mono := log_div_sqrt_antitoneOn e2 (e2.trans big) big
  have high := log_le_log (by norm_num : 0 < (400000000 : ℝ))
    (by norm_num : (400000000 : ℝ) ≤ 2^29)
  rw [log_pow] at high
  have sqc : √(400000000 : ℝ) = 20000 := by norm_num
  have : log x / √x ≤ 0.00105 := by
    apply mono.trans
    change log (400000000 : ℝ) / √(400000000 : ℝ) ≤ 0.00105
    rw [sqc]
    norm_num at high ⊢
    linarith [log_two_lt_d9]
  exact (div_le_iff₀ (sqrt_pos.2 (by linarith))).mp this

private lemma theta_lower {n : ℕ} (hn : 400000000 ≤ n) :
    0.690 * n ≤ Chebyshev.theta n := by
  have big : (400000000 : ℝ) ≤ n := by exact_mod_cast hn
  have pos : (0 : ℝ) < n := by linarith
  have lb := (log_bounds big).2
  have sq := sq_sqrt pos.le
  have root : (20000 : ℝ) ≤ √(n : ℝ) := by
    calc
      (20000 : ℝ) = √(400000000 : ℝ) := by norm_num
      _ ≤ _ := sqrt_le_sqrt big
  have lg := log_le_log (show 0 < (n : ℝ) + 1 by positivity)
    (by linarith : (n : ℝ) + 1 ≤ 2 * n)
  rw [log_mul (by norm_num) pos.ne'] at lg
  have loss : log ((n : ℝ)+1) ≤ 0.0001 * n := by
    nlinarith [mul_nonneg (show 0 ≤ √(n : ℝ) - 20000 by linarith) (sqrt_nonneg (n : ℝ)), log_two_lt_d9]
  have h := Chebyshev.theta_ge n
  nlinarith [mul_le_mul_of_nonneg_left lb (sqrt_nonneg (n : ℝ)),
    mul_le_mul_of_nonneg_right log_two_gt_d9.le pos.le]

private lemma top_quarter {n : ℕ} (hn : 400000000 ≤ n) :
    (n : ℝ) / 4 * (Chebyshev.theta n - Chebyshev.theta (n/4 : ℕ)) ≤ mass n * log n := by
  let s := n.primesLE \ (n/4).primesLE
  have leN : n / 4 ≤ n := Nat.div_le_self _ _
  have subset : (n/4).primesLE ⊆ n.primesLE := by
    intro q member
    obtain ⟨below, prime⟩ := Nat.mem_primesLE.mp member
    exact Nat.mem_primesLE.mpr ⟨below.trans leN, prime⟩
  have diff : Chebyshev.theta n - Chebyshev.theta (n/4 : ℕ) = ∑ q ∈ s, log (q : ℝ) := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log]
    apply sub_eq_iff_eq_add.mpr
    exact (Finset.sum_sdiff subset).symm
  have logpos : 0 ≤ log (n : ℝ) := log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  rw [diff, Finset.mul_sum, mass, Finset.sum_mul]
  calc
    _ ≤ ∑ q ∈ s, (q : ℝ) * log n := by
      apply Finset.sum_le_sum
      intro q hq
      obtain ⟨member, outside⟩ := Finset.mem_sdiff.mp hq
      obtain ⟨le, prime⟩ := Nat.mem_primesLE.mp member
      have lt : n / 4 < q := by
        by_contra! opp
        exact outside (Nat.mem_primesLE.mpr ⟨opp, prime⟩)
      have times : n ≤ 4 * q := by omega
      have real_le : (n : ℝ) ≤ 4 * q := by exact_mod_cast times
      have qpos : (0 : ℝ) < q := by exact_mod_cast prime.pos
      have smalllog := log_le_log qpos (show (q : ℝ) ≤ n by exact_mod_cast le)
      exact mul_le_mul (by linarith) smalllog
        (log_nonneg (show 1 ≤ (q : ℝ) by exact_mod_cast prime.one_le)) qpos.le
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
      (by intro q _ _; exact mul_nonneg (Nat.cast_nonneg q) logpos)

/-- Explicit lower mass bound using only primes in the top three quarters. -/
theorem lower {n : ℕ} (hn : 400000000 ≤ n) : 0.085 * (n : ℝ)^2 ≤ mass n * log n := by
  have upperSmall := Chebyshev.theta_le_log4_mul_x (show 0 ≤ ((n/4 : ℕ) : ℝ) by positivity)
  rw [log_four] at upperSmall
  have small : 4 * ((n/4 : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : 4 * (n/4) ≤ n)
  have c : 2 * log 2 ≤ (1.39 : ℝ) := by linarith [log_two_lt_d9]
  have massGap : 0.34 * n ≤ Chebyshev.theta n - Chebyshev.theta (n/4 : ℕ) := by
    nlinarith [theta_lower hn, mul_le_mul_of_nonneg_right c (Nat.cast_nonneg (n/4))]
  nlinarith [top_quarter hn, mul_le_mul_of_nonneg_left massGap (Nat.cast_nonneg n)]

end LogPrimeMass
