import Mathlib

namespace OMA.S_mo_212985.ThreeRankBounds

/-- The interpolated prime rank at the cutoff uses a fraction of one prime jump. -/
theorem interpolated_rank :
    (7959074255230-1 : ℚ) +
      (1001680542357529827395597654-1001680542357323803909420328 : ℚ)/255822213231881
      = 2036107991249773722639933075/255822213231881 := by norm_num

private def i₀ : ℚ := 2036107991249773722639933075/255822213231881
private def j₀ : ℚ := 44004190826299
private def a₀sq : ℚ := 8*1001680542357529827395597654+1

/-- Rational one-sided bounds on both projections, after squaring. -/
theorem frontier_signs :
    (j₀ + (5718460/1000000)*i₀)^2 < a₀sq ∧
    a₀sq < (2*j₀ + (189653/1000000)*i₀)^2 := by
  norm_num [j₀, i₀, a₀sq]

/-- At a triple d=2t+1-2j is odd. If d is positive and d/i<1/5,
the reduced denominator of d/i must exceed five. -/
theorem small_denominators {i d n m : ℤ}
    (ipos : 0 < i) (npos : 0 < n) (mpos : 0 < m)
    (share : d*m = i*n) (bound : 5*d < i) : 5 < m := by
  have scaled := mul_lt_mul_of_pos_right bound mpos
  have hn : 0 ≤ n-1 := by omega
  by_contra! small
  have product := mul_le_mul_of_nonneg_left small ipos.le
  nlinarith [mul_nonneg ipos.le hn]

#print axioms interpolated_rank
#print axioms frontier_signs
#print axioms small_denominators

/-- No fraction in (1,16/15) has positive denominator at most fifteen.
The fraction need not be reduced. -/
theorem product_denominator {p q a m : ℤ} (qpos : 0 < q) (mpos : 0 < m)
    (large : q < p) (small : 15*p < 16*q) (share : p*m = q*a) : 15 < m := by
  have first := mul_lt_mul_of_pos_right large mpos
  rw [share] at first
  have integers : m + 1 ≤ a := by
    by_contra! h
    have := mul_le_mul_of_nonneg_left (show a ≤ m by omega) qpos.le
    omega
  have last := mul_lt_mul_of_pos_right small mpos
  have aid := mul_le_mul_of_nonneg_left integers qpos.le
  by_contra! wrong
  have bound := mul_le_mul_of_nonneg_left wrong qpos.le
  nlinarith

theorem product_at_known_triple :
    (5 : ℤ) * (2*7+1-2*5) = 5^2 := by decide

#print axioms product_denominator
#print axioms product_at_known_triple

end OMA.S_mo_212985.ThreeRankBounds
