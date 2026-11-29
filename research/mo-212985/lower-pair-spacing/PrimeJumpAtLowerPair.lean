import FourthMeissel
import LowerPairSpacing
import PrimeJumpScales

namespace OMA.S_mo_212985.LowerPairSpacing

open Progress FourthMeissel Real

private theorem real_mass (n : ℕ) : (primes (n : ℤ) : ℝ) = LogPrimeMass.mass n := by
  rw [← cast_primePrefix]
  simp [primePrefix, LogPrimeMass.mass]

/-- Real scale estimates from the lower coincidence alone. -/
theorem genuine_lower_scales {b t : ℕ} (large : 400000000 ≤ b)
    (joint : total (t : ℤ) = others (b : ℤ)) :
    t < b ∧ 0 < log (b : ℝ) ∧ 60 * log (b : ℝ) ≤ b ∧
    (23/25 : ℝ) * b ≤ t ∧ ((b : ℝ) - t) * log b ≤ (3/2 : ℝ) * b := by
  have big : (400000000 : ℝ) ≤ b := by exact_mod_cast large
  have pos : 0 < log (b : ℝ) := log_pos (by linarith)
  have pairInt : 2 * primes (b : ℤ) = ((b : ℤ) - t) * (b+t+1) := by
    nlinarith only [joint, partition (b : ℤ), twice_total b, twice_total t]
  have pair : 2 * LogPrimeMass.mass b = ((b : ℝ) - t) * (b+t+1) := by
    rw [← real_mass]
    exact_mod_cast pairInt
  have masspos : 0 < LogPrimeMass.mass b := by
    have m := LogPrimeMass.lower large
    by_contra! opp
    nlinarith only [m, mul_nonpos_of_nonpos_of_nonneg opp pos.le,
      sq_pos_of_pos (show 0 < (b : ℝ) by linarith)]
  have order : t < b := by
    by_contra! inverted
    have rev : (b : ℝ) ≤ t := by exact_mod_cast inverted
    have h := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr rev)
      (show 0 ≤ (b : ℝ) + t + 1 by positivity)
    linarith
  have scale := LogPrimeMass.lower_scales large (show (t : ℝ) ≤ b by exact_mod_cast order.le)
    (Nat.cast_nonneg t) pair
  exact ⟨order, pos, scale.2.2, scale.1, scale.2.1⟩

theorem genuine_scales {b t p : ℕ} (large : 400000000 ≤ b)
    (joint : total (t : ℤ) = others (b : ℤ)) (cross : primes (p : ℤ) - p < total (t : ℤ)) :
    t < b ∧ 0 < log (b : ℝ) ∧ 60 * log (b : ℝ) ≤ b ∧
    (23/25 : ℝ) * b ≤ t ∧ ((b : ℝ) - t) * log b ≤ (3/2 : ℝ) * b ∧
    (p : ℝ) < (3/5 : ℝ) * b * log b := by
  obtain ⟨order, pos, size, root, diff⟩ := genuine_lower_scales large joint
  have intBound : 2 * primes (p : ℤ) ≤ (b : ℤ)*(b+1)+2*p := by
    have positive : 0 ≤ primes (b : ℤ) := by rw [← cast_primePrefix]; positivity
    linarith only [cross, joint, positive, partition (b : ℤ), twice_total b]
  have bound : 2 * LogPrimeMass.mass p ≤ (b : ℝ)*(b+1)+2*p := by
    rw [← real_mass]
    exact_mod_cast intBound
  exact ⟨order, pos, size, root, diff,
    LogPrimeMass.upper_cut_scale large (by linarith)⟩

theorem genuine_width {b t p : ℕ} (large : 400000000 ≤ b)
    (joint : total (t : ℤ) = others (b : ℤ)) (cross : primes (p : ℤ) - p < total (t : ℤ)) :
    2 * ((b : ℤ)-t+1)^2 * p ≤ (2*((b : ℤ)-t)+1)*t*((b : ℤ)+1) := by
  obtain ⟨order, lpos, size, tlarge, hsmall, psmall⟩ := genuine_scales large joint cross
  apply width_of_product order.le (Int.natCast_nonneg p)
  exact_mod_cast product_of_scaled_bounds lpos size (show (t : ℝ) ≤ b by exact_mod_cast order.le)
    tlarge hsmall psmall.le

/-- Using the genuine lower prime mass, the two sums at the upper endpoint are triangular
exactly when that endpoint equals the lower target. -/
theorem two_triangles_at_top_iff {b t p : ℕ} (large : 400000000 ≤ b)
    (joint : total (t : ℤ) = others (b : ℤ)) (below : primes (p : ℤ) - p < total (t : ℤ))
    (above : total (t : ℤ) ≤ primes (p : ℤ)) :
    (∃ a c : ℕ, total (a : ℤ) = primes (p : ℤ) ∧
      total (c : ℤ) = primes (p : ℤ) + primes (b : ℤ)) ↔ primes (p : ℤ) = total (t : ℤ) := by
  have order := (genuine_scales large joint below).1
  apply jump_top_is_pair_iff order rfl _ below above (genuine_width large joint below)
  linarith only [joint, partition (b : ℤ)]

#print axioms genuine_scales
#print axioms genuine_width
#print axioms two_triangles_at_top_iff

end OMA.S_mo_212985.LowerPairSpacing
