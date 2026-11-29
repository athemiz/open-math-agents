import ThetaMass

namespace FiniteChebyshev

open Real
open scoped BigOperators

set_option exponentiation.threshold 4096
set_option maxRecDepth 10000

private theorem log_upper {x : ℝ} {k : ℕ} (pos : 0 < x) (powBound : x^100 ≤ (2:ℝ)^k) :
    100 * log x ≤ (k : ℝ)*log 2 := by
  have h := log_le_log (pow_pos pos 100) powBound
  simpa only [log_pow, Nat.cast_ofNat] using h

private lemma log8k : log 8000 ≤ 9 := by
  have h := log_upper (k := 1297) (by norm_num : (0:ℝ)<8000)
    (by exact_mod_cast (by decide : (8000:ℕ)^100 ≤ 2^1297))
  norm_num at h
  linarith [log_two_lt_d9]
private lemma log40k : log 40000 ≤ 10.6 := by
  have h := log_upper (k := 1529) (by norm_num : (0:ℝ)<40000)
    (by exact_mod_cast (by decide : (40000:ℕ)^100 ≤ 2^1529))
  norm_num at h
  linarith [log_two_lt_d9]
private lemma log800k : log 800000 ≤ 13.6 := by
  have h := log_upper (k := 1961) (by norm_num : (0:ℝ)<800000)
    (by exact_mod_cast (by decide : (800000:ℕ)^100 ≤ 2^1961))
  norm_num at h
  linarith [log_two_lt_d9]
private lemma log8m : log 8000000 ≤ 16 := by
  have h := log_upper (k := 2294) (by norm_num : (0:ℝ)<8000000)
    (by exact_mod_cast (by decide : (8000000:ℕ)^100 ≤ 2^2294))
  norm_num at h
  linarith [log_two_lt_d9]
private lemma log9m : log 9000000 ≤ 16.1 := by
  have h := log_upper (k := 2311) (by norm_num : (0:ℝ)<9000000)
    (by exact_mod_cast (by decide : (9000000:ℕ)^100 ≤ 2^2311))
  norm_num at h
  linarith [log_two_lt_d9]
private lemma log36b : log 3600000000 ≤ 22.1 := by
  have h := log_upper (k := 3175) (by norm_num : (0:ℝ)<3600000000)
    (by exact_mod_cast (by decide : (3600000000:ℕ)^100 ≤ 2^3175))
  norm_num at h
  linarith [log_two_lt_d9]

private theorem theta_from_log {n : ℕ} {N R K s a : ℝ} (scale : N ≤ n)
    (anchor : 8000 ≤ N) (root : R^2 ≤ N) (rpos : 70 ≤ R)
    (logN : log N ≤ K) (err : K ≤ s*R) (spos : 0 ≤ s)
    (coef : 0 ≤ 0.693-2*s-a) (margin : s+0.01 ≤ (0.693-2*s-a)*R) :
    a*n ≤ Chebyshev.theta n := by
  have npos : (0 : ℝ) < n := by linarith
  have rootN : R ≤ √N := (le_sqrt (by linarith) (by linarith)).mpr root
  have rootn : R ≤ √(n : ℝ) := rootN.trans (sqrt_le_sqrt scale)
  have e : exp 2 ≤ N := by
    rw [show (2:ℝ) = 1+1 by norm_num, exp_add]
    nlinarith [mul_self_lt_mul_self (exp_pos 1).le exp_one_lt_three]
  have mono := log_div_sqrt_antitoneOn e (e.trans scale) scale
  have base : log N / √N ≤ s := (div_le_iff₀ (sqrt_pos.2 (by linarith))).mpr
    (logN.trans (err.trans (mul_le_mul_of_nonneg_left rootN spos)))
  have logn := (div_le_iff₀ (sqrt_pos.2 npos)).mp (mono.trans base)
  have succLog := log_le_log (by positivity : 0 < (n : ℝ)+1)
    (by linarith : (n:ℝ)+1 ≤ 2*n)
  rw [log_mul (by norm_num) npos.ne'] at succLog
  have m := margin.trans (mul_le_mul_of_nonneg_left rootn coef)
  have doubleLoss : √(n:ℝ) * log n ≤ s * n := calc
    _ ≤ √(n:ℝ) * (s*√(n:ℝ)) := mul_le_mul_of_nonneg_left logn (sqrt_nonneg _)
    _ = s*(√(n:ℝ))^2 := by ring
    _ = _ := by rw [sq_sqrt npos.le]
  have budget : (s + 0.01) * √(n:ℝ) ≤ (0.693-2*s-a)*n := calc
    _ ≤ ((0.693-2*s-a)*√(n:ℝ))*√(n:ℝ) := mul_le_mul_of_nonneg_right m (sqrt_nonneg _)
    _ = (0.693-2*s-a)*(√(n:ℝ))^2 := by ring
    _ = _ := by rw [sq_sqrt npos.le]
  nlinarith only [Chebyshev.theta_ge n, succLog, logn, log_two_lt_d9,
    mul_le_mul_of_nonneg_left (show (0.693:ℝ) ≤ log 2 by linarith [log_two_gt_d9]) npos.le,
    doubleLoss, budget, rootn, rpos]

private theorem large_mass {n b : ℕ} {c a v : ℝ} (bmin : 1000 ≤ b) (rel : (n:ℝ)=c*b)
    (apos : 0 ≤ a) (vpos : 0 ≤ v) (theta : a*n ≤ Chebyshev.theta n)
    (logn : log n ≤ v) (numerical : 1.002*1.39*v < (a*c)^2) :
    (b:ℝ)*(b+1)/2 < ∑ q ∈ n.primesLE, (q:ℝ) := by
  let m : ℝ := ∑ q ∈ n.primesLE, (q : ℝ)
  change (b : ℝ)*(b+1)/2 < m
  have mnon : 0 ≤ m := Finset.sum_nonneg fun q _ => Nat.cast_nonneg _
  have lhs := mul_self_le_mul_self (mul_nonneg apos (Nat.cast_nonneg n)) theta
  have upper := ThetaMass.theta_sq_le_mass n
  change Chebyshev.theta n^2 ≤ 2*log 4*(m*log n) at upper
  have log4 : 2*log 4 ≤ (2.78:ℝ) := by
    rw [show (4 : ℝ) = 2^2 by norm_num, log_pow]
    norm_num
    linarith [log_two_lt_d9]
  have h : (a*(n:ℝ))^2 ≤ 2.78*(m*v) := by
    refine (by nlinarith only [lhs] : (a*(n:ℝ))^2 ≤ Chebyshev.theta n^2) |>.trans
      (upper.trans (mul_le_mul log4 (mul_le_mul_of_nonneg_left logn mnon) ?_ (by norm_num)))
    exact mul_nonneg mnon (log_natCast_nonneg n)
  have b0 : (1000:ℝ) ≤ b := by exact_mod_cast bmin
  have bpos : (0:ℝ) < b := by linarith
  have small : (b:ℝ)+1 ≤ 1.002*b := by linarith
  by_contra! tiny
  have tmp := mul_le_mul_of_nonneg_left small bpos.le
  have limit := mul_le_mul_of_nonneg_right (by nlinarith only [tiny, tmp] : 2*m ≤ 1.002*(b:ℝ)^2) vpos
  have strict := mul_lt_mul_of_pos_right numerical (sq_pos_of_pos bpos)
  rw [rel] at h
  nlinarith only [h, limit, strict]

/-- At the finite intermediate cutoffs a fixed multiple of the lower cutoff already
exceeds its whole triangular sum in prime mass. -/
theorem mass_at_eight {b : ℕ} (lo : 1000 ≤ b) (hi : b ≤ 1000000) :
    (b:ℝ)*(b+1)/2 < ∑ q ∈ (8*b).primesLE, (q:ℝ) := by
  have rel : ((8*b : ℕ):ℝ) = 8*(b:ℝ) := by simp
  have pos : 0 < ((8*b : ℕ):ℝ) := by exact_mod_cast (by omega : 0 < 8*b)
  by_cases small : b ≤ 5000
  · apply large_mass (c:=8) (a:=0.49) (v:=10.6) lo rel (by norm_num) (by norm_num)
    · apply theta_from_log (N:=8000) (R:=89.4) (K:=9) (s:=0.10068)
        (by exact_mod_cast (by omega : 8000 ≤ 8*b)) (by norm_num) (by norm_num) (by norm_num) log8k <;> norm_num
    · exact (log_le_log pos (by exact_mod_cast (by omega : 8*b ≤ 40000))).trans log40k
    · norm_num
  by_cases mid : b ≤ 100000
  · apply large_mass (c:=8) (a:=0.585) (v:=13.6) lo rel (by norm_num) (by norm_num)
    · apply theta_from_log (N:=40000) (R:=200) (K:=10.6) (s:=0.053)
        (by exact_mod_cast (by omega : 40000 ≤ 8*b)) (by norm_num) (by norm_num) (by norm_num) log40k <;> norm_num
    · exact (log_le_log pos (by exact_mod_cast (by omega : 8*b ≤ 800000))).trans log800k
    · norm_num
  · apply large_mass (c:=8) (a:=0.66) (v:=16) lo rel (by norm_num) (by norm_num)
    · apply theta_from_log (N:=800000) (R:=894) (K:=13.6) (s:=0.01522)
        (by exact_mod_cast (by omega : 800000 ≤ 8*b)) (by norm_num) (by norm_num) (by norm_num) log800k <;> norm_num
    · exact (log_le_log pos (by exact_mod_cast (by omega : 8*b ≤ 8000000))).trans log8m
    · norm_num

theorem mass_at_nine {b : ℕ} (lo : 1000000 ≤ b) (hi : b ≤ 400000000) :
    (b:ℝ)*(b+1)/2 < ∑ q ∈ (9*b).primesLE, (q:ℝ) := by
  have pos : 0 < ((9*b : ℕ):ℝ) := by exact_mod_cast (by omega : 0 < 9*b)
  apply large_mass (c:=9) (a:=0.68) (v:=22.1) (by omega) (by simp) (by norm_num) (by norm_num)
  · apply theta_from_log (N:=9000000) (R:=3000) (K:=16.1) (s:=0.00537)
      (by exact_mod_cast (by omega : 9000000 ≤ 9*b)) (by norm_num) (by norm_num) (by norm_num) log9m <;> norm_num
  · exact (log_le_log pos (by exact_mod_cast (by omega : 9*b ≤ 3600000000))).trans log36b
  · norm_num

end FiniteChebyshev
