import Mathlib

namespace OMA.S_mo_212985.RankCountEnvelope

open Finset

/-- Splitting at 4^h turns Chebyshev's theta bound into a linear bound for
the prime count, with an explicit additive constant at every scale. -/
theorem prime_count (x h : ℕ) :
    h * Nat.count Nat.Prime x ≤ x + h * 4^h := by
  classical
  let s := Nat.primesLE x
  let small := s.filter (fun p => p < 4^h)
  have few : small.card ≤ 4^h := by
    calc
      small.card ≤ (Finset.range (4^h)).card := by
        apply Finset.card_le_card
        intro p hp
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
      _ = _ := Finset.card_range _
  have point (p : ℕ) (_hp : p ∈ s) :
      (h:ℝ)*Real.log 4 ≤ Real.log (p:ℝ) + (if p < 4^h then (h:ℝ)*Real.log 4 else 0) := by
    split_ifs with hc
    · linarith [Real.log_natCast_nonneg p]
    · have hb : (4:ℝ)^h ≤ (p:ℝ) := by exact_mod_cast (Nat.le_of_not_gt hc)
      have hl := Real.log_le_log (by positivity : 0 < (4:ℝ)^h) hb
      rw [Real.log_pow] at hl
      linarith
  have hs := Finset.sum_le_sum point
  rw [Finset.sum_add_distrib, ← Finset.sum_filter] at hs
  simp only [Finset.sum_const, nsmul_eq_mul] at hs
  change (s.card:ℝ)*((h:ℝ)*Real.log 4) ≤
    (∑ p ∈ s, Real.log (p:ℝ))+(small.card:ℝ)*((h:ℝ)*Real.log 4) at hs
  have hc := Chebyshev.theta_le_log4_mul_x (x := (x:ℝ)) (by positivity)
  rw [Chebyshev.theta_eq_sum_primesLE_log] at hc
  have hs' : (h*s.card:ℕ) ≤ x+h*small.card := by
    have hh : ((h:ℝ)*(s.card:ℝ))*Real.log 4 ≤
        ((x:ℝ)+(h:ℝ)*(small.card:ℝ))*Real.log 4 := by
      change (∑ p ∈ s, Real.log (p:ℝ)) ≤ _ at hc
      linarith only [hs,hc]
    have := (mul_le_mul_iff_left₀ (by positivity : 0 < Real.log 4)).mp hh
    exact_mod_cast this
  have hcount : Nat.count Nat.Prime x ≤ s.card := by
    change Nat.primeCounting' x ≤ (Nat.primesLE x).card
    rw [Nat.primesLE_card_eq_primeCounting, Nat.primeCounting_eq_primeCounting'_succ]
    exact Nat.count_monotone Nat.Prime (by omega)
  exact (Nat.mul_le_mul_left h hcount).trans
    (hs'.trans (Nat.add_le_add_left (Nat.mul_le_mul_left h few) x))

#print axioms prime_count

end OMA.S_mo_212985.RankCountEnvelope
