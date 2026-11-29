import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic

namespace ThetaMass

open Real
open scoped BigOperators

private noncomputable def moment (n : ℕ) : ℝ :=
  ∑ q ∈ n.primesLE, (q : ℝ)*log q

private theorem theta_sq_le_moment (n : ℕ) :
    Chebyshev.theta n ^ 2 ≤ 2*log 4*moment n := by
  induction n with
  | zero => simp [moment]
  | succ n ih =>
    by_cases prime : (n+1).Prime
    · have theta : Chebyshev.theta (n+1 : ℕ) = Chebyshev.theta n + log (n+1 : ℕ) := by
        rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log,
          Nat.primesLE_succ, if_pos prime, Finset.sum_insert (Nat.notMem_primesLE _), add_comm]
      have m : moment (n+1) = moment n + ((n+1 : ℕ) : ℝ)*log (n+1 : ℕ) := by
        simp [moment, Nat.primesLE_succ, prime, Nat.notMem_primesLE, add_comm]
      have pos : 0 ≤ log (n+1 : ℕ) := log_nonneg (by exact_mod_cast (by omega : 1 ≤ n+1))
      have bound := Chebyshev.theta_le_log4_mul_x (show 0 ≤ ((n+1 : ℕ) : ℝ) by positivity)
      have step := mul_le_mul_of_nonneg_right bound pos
      rw [theta] at step ⊢
      rw [m]
      nlinarith only [ih, step, sq_nonneg (log (n+1 : ℕ))]
    · have theta : Chebyshev.theta (n+1 : ℕ) = Chebyshev.theta n := by
        simp only [Chebyshev.theta_eq_sum_primesLE_log, Nat.primesLE_succ, if_neg prime]
      have m : moment (n+1) = moment n := by simp only [moment, Nat.primesLE_succ, if_neg prime]
      rwa [theta, m]

/-- Telescoping at each prime converts an upper bound for θ(x)/x into a lower
bound on the true prime sum in terms of θ(n). -/
theorem theta_sq_le_mass (n : ℕ) :
    Chebyshev.theta n ^ 2 ≤ 2 * log 4 * ((∑ q ∈ n.primesLE, (q : ℝ)) * log n) := by
  refine (theta_sq_le_moment n).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [moment, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro q member
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg q)
  exact log_le_log (by exact_mod_cast (Nat.prime_of_mem_primesLE member).pos)
    (by exact_mod_cast Nat.le_of_mem_primesLE member)

#print axioms theta_sq_le_mass

end ThetaMass
