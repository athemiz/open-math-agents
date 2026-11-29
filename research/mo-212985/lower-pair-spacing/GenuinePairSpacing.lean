import BaseDaProva
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OMA.S_mo_212985.GenuinePairSpacing

open Progress

private theorem others_succ (n : ℕ) :
    others (↑(n + 1) : ℤ) = others (n : ℤ) + (if (n + 1).Prime then 0 else (↑(n + 1) : ℤ)) := by
  have interval : Finset.Icc (1 : ℤ) (↑(n + 1) : ℤ) =
      insert (↑(n + 1) : ℤ) (Finset.Icc 1 (n : ℤ)) := by
    ext z
    simp only [Finset.mem_Icc, Finset.mem_insert, Nat.cast_succ]
    omega
  unfold others
  rw [interval, Finset.filter_insert]
  by_cases h : (n + 1).Prime
  · simp [h]
  · simp [h, add_comm]

private theorem others_mono : Monotone (fun n : ℕ => others (n : ℤ)) := by
  intro a b order
  unfold others
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro z member
    have both := Finset.mem_filter.mp member
    have interval := Finset.mem_Icc.mp both.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨interval.1, by omega⟩, both.2⟩
  · intro z member _
    have lower := (Finset.mem_Icc.mp (Finset.mem_filter.mp member).1).1
    omega

private theorem previous_nonprime {n : ℕ} (big : 3 ≤ n) (next : (n + 1).Prime) : ¬ n.Prime := by
  intro prime
  have oldOdd := prime.eq_two_or_odd.resolve_left (by omega)
  have newOdd := next.eq_two_or_odd.resolve_left (by omega)
  omega

/-- If the first `w` positions after `B` contain `d` nonprimes, their total is
between `d B + T(d)` and `d B + d(d+1)`. The width bound includes the
possible extra prime at the right endpoint. -/
theorem nonprime_tail_envelope {B : ℕ} (Blarge : 3 ≤ B) (w : ℕ) :
    ∃ d : ℕ, d ≤ w ∧ w ≤ 2 * d + (if (B + w).Prime then 1 else 0) ∧
      (d : ℤ) * (2 * (B : ℤ) + d + 1) ≤ 2 * (others (↑(B + w) : ℤ) - others (B : ℤ)) ∧
      2 * (others (↑(B + w) : ℤ) - others (B : ℤ)) ≤ 2 * (d : ℤ) * ((B : ℤ) + d + 1) := by
  induction w with
  | zero => exact ⟨0, by simp, by simp, by simp, by simp⟩
  | succ w ih =>
    obtain ⟨d, count, width, low, high⟩ := ih
    have step : others (↑(B + (w + 1)) : ℤ) =
        others (↑(B + w) : ℤ) + (if (B + (w + 1)).Prime then 0 else (↑(B + (w + 1)) : ℤ)) := by
      simpa only [Nat.add_assoc] using others_succ (B + w)
    by_cases next : (B + (w + 1)).Prime
    · have prev := previous_nonprime (n := B + w) (by omega) (by simpa only [Nat.add_assoc] using next)
      have oldWidth : w ≤ 2 * d := by simpa only [if_neg prev, add_zero] using width
      rw [if_pos next, add_zero] at step
      refine ⟨d, by omega, ?_, ?_, ?_⟩
      · rw [if_pos next]; omega
      · rwa [step]
      · rwa [step]
    · have wide : w ≤ 2 * d + 1 := by split at width <;> omega
      have wLow : (d : ℤ) + 1 ≤ (w : ℤ) + 1 := by omega
      have wHigh : (w : ℤ) + 1 ≤ 2 * ((d : ℤ) + 1) := by omega
      rw [if_neg next] at step
      refine ⟨d + 1, by omega, ?_, ?_, ?_⟩
      · rw [if_neg next]; omega
      · rw [step]
        push_cast at low ⊢
        nlinarith only [low, wLow]
      · rw [step]
        push_cast at high ⊢
        nlinarith only [high, wHigh]

private theorem total_mono : Monotone (fun n : ℕ => total (n : ℤ)) := by
  intro a b order
  have prod := mul_nonneg (show 0 ≤ (b : ℤ) - a by omega) (show 0 ≤ (b : ℤ) + a + 1 by omega)
  nlinarith only [twice_total a, twice_total b, prod]

/-- At two distinct lower hits the triangular rank increases by more than
the nonprime rank does. The positive excess in rank forces a quadratic
inequality in the number of new nonprimes. -/
theorem necessary_gap {t t' B B' : ℕ} (Blarge : 3 ≤ B) (tB : t < B)
    (first : total (t : ℤ) = others (B : ℤ)) (second : total (t' : ℤ) = others (B' : ℤ))
    (rising : total (t : ℤ) < total (t' : ℤ)) :
    ∃ d : ℕ, d < t' - t ∧
      (d : ℤ) * ((B : ℤ) + 1) ≤ total (t' : ℤ) - total (t : ℤ) ∧
      2 * ((t : ℤ) + 1) ≤ 2 * (d : ℤ) * ((B : ℤ) - t) + (d : ℤ) * ((d : ℤ) - 1) := by
  have tOrder : t < t' := by
    by_contra! gt
    exact (not_le_of_gt rising) (total_mono gt)
  have BOrder : B ≤ B' := by
    by_contra! gt
    have backwards : others (B' : ℤ) ≤ others (B : ℤ) := others_mono gt.le
    rw [← first, ← second] at backwards
    exact (not_le_of_gt rising) backwards
  have BShift : B + (B' - B) = B' := by omega
  obtain ⟨d, _, _, low, high⟩ := nonprime_tail_envelope Blarge (B' - B)
  rw [BShift, ← first, ← second] at low high
  let j := t' - t
  have jPos : 0 < j := by dsimp [j]; omega
  have tShift : (t' : ℤ) = (t : ℤ) + (j : ℤ) := by dsimp [j]; omega
  have mass : 2 * (total (t' : ℤ) - total (t : ℤ)) = (j : ℤ) * (2 * (t : ℤ) + j + 1) := by
    have triangle := twice_total t'
    calc
      _ = (t' : ℤ) * ((t' : ℤ) + 1) - (t : ℤ) * ((t : ℤ) + 1) := by
        linarith only [triangle, twice_total t]
      _ = _ := by rw [tShift]; ring
  have dlt : d < j := by
    by_contra! wrong
    have jd : (j : ℤ) ≤ (d : ℤ) := by omega
    have prod : (j : ℤ) * (2 * (B : ℤ) + j + 1) ≤ (d : ℤ) * (2 * (B : ℤ) + d + 1) :=
      mul_le_mul jd (by omega) (by omega) (by omega)
    have pos := mul_pos (show 0 < (j : ℤ) by omega) (show 0 < (B : ℤ) - t by omega)
    nlinarith only [prod, pos, low, mass]
  have jlower : ((d : ℤ) + 1) * (2 * (t : ℤ) + d + 2) ≤ (j : ℤ) * (2 * (t : ℤ) + j + 1) :=
    mul_le_mul (by omega) (by omega) (by omega) (by omega)
  have md : 0 ≤ (d : ℤ) * ((d : ℤ) - 1) := by
    by_cases zero : d = 0
    · simp [zero]
    · exact mul_nonneg (by omega) (by omega)
  exact ⟨d, dlt, by nlinarith only [low, md], by nlinarith only [jlower, mass, high]⟩

/-- A later genuine lower hit lies outside a jump of the prescribed width.
The logarithmic scale estimates are required only at the smaller hit. -/
theorem gap_of_scaled_bounds {t t' B B' : ℕ} {p : ℤ} {L : ℝ} (Blarge : 3 ≤ B) (tB : t < B)
    (first : total (t : ℤ) = others (B : ℤ)) (second : total (t' : ℤ) = others (B' : ℤ))
    (rising : total (t : ℤ) < total (t' : ℤ))
    (Lpos : 0 < L) (size : 9 * L^2 ≤ (B : ℝ)) (tlarge : (23 / 25 : ℝ) * B ≤ t)
    (hsmall : ((B : ℝ) - t) * L ≤ (3 / 2 : ℝ) * B) (psmall : (p : ℝ) ≤ (3 / 5 : ℝ) * B * L) :
    p ≤ total (t' : ℤ) - total (t : ℤ) := by
  by_contra! short
  obtain ⟨d, _, lower, forced⟩ := necessary_gap Blarge tB first second rising
  have interval : (d : ℝ) * ((B : ℝ) + 1) < (p : ℝ) := by exact_mod_cast lower.trans_lt short
  have need : 2 * ((t : ℝ) + 1) ≤ 2 * (d : ℝ) * ((B : ℝ) - t) + (d : ℝ) * ((d : ℝ) - 1) := by
    exact_mod_cast forced
  have d0 : 0 ≤ (d : ℝ) := by positivity
  have Bpos : 0 < (B : ℝ) := by linarith only [size, pow_pos Lpos 2]
  have h0 : 0 ≤ (B : ℝ) - t := by exact_mod_cast (show (0 : ℤ) ≤ (B : ℤ) - t by omega)
  have dSmall : (d : ℝ) ≤ (3 / 5 : ℝ) * L := by
    apply le_of_mul_le_mul_right _ Bpos
    nlinarith only [interval, psmall, d0]
  have linearTerm : (d : ℝ) * ((B : ℝ) - t) ≤ (9 / 10 : ℝ) * B := calc
    _ ≤ ((3 / 5 : ℝ) * L) * ((B : ℝ) - t) := mul_le_mul_of_nonneg_right dSmall h0
    _ = (3 / 5 : ℝ) * (((B : ℝ) - t) * L) := by ring
    _ ≤ (9 / 10 : ℝ) * B := by nlinarith only [hsmall]
  have squareTerm : (d : ℝ)^2 ≤ (9 / 25 : ℝ) * L^2 := by
    have compare := mul_self_le_mul_self d0 dSmall
    nlinarith only [compare]
  nlinarith only [need, linearTerm, squareTerm, d0, size, tlarge]

#print axioms nonprime_tail_envelope
#print axioms necessary_gap
#print axioms gap_of_scaled_bounds

end OMA.S_mo_212985.GenuinePairSpacing
