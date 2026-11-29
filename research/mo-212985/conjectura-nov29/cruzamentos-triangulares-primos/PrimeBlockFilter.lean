import Mathlib

namespace OMA.S_mo_212985.PrimeBlockFilter

/-- For an exact triangular hit inside a block, the approximation error
forces the numerator quotient into a narrow interval and fixes the rank
modulo the denominator. Everything here is an integer. -/
theorem interval_and_rank
    {t r p k u A Q D O Omax H Hmax L : ℤ}
    (len : 0 ≤ k ∧ k ≤ L) (denom : 0 < Q)
    (off : 0 ≤ O ∧ O ≤ Omax) (quad : 0 ≤ H ∧ H ≤ Hmax)
    (hit : r + u*t + H = k*p + O)
    (approx : D = Q*p - A*t) :
    ∃ z : ℤ,
      Q*r - (max 0 (L*D) + Q*Omax) ≤ z*t ∧
      z*t ≤ Q*r - (min 0 (L*D) - Q*Hmax) ∧
      z ≡ A*k [ZMOD Q] := by
  have identity : Q*r = (A*k-Q*u)*t + k*D + Q*O - Q*H := by
    calc
      Q*r = Q*(k*p+O-u*t-H) := by rw [show r=k*p+O-u*t-H by linarith]
      _ = _ := by rw [approx]; ring
  refine ⟨A*k-Q*u, ?_, ?_, ?_⟩
  · have up : k*D ≤ max 0 (L*D) := by
      by_cases hD : 0 ≤ D
      · exact (mul_le_mul_of_nonneg_right len.2 hD).trans (le_max_right _ _)
      · exact (mul_nonpos_of_nonneg_of_nonpos len.1 (le_of_not_ge hD)).trans (le_max_left _ _)
    nlinarith only [identity, up, mul_le_mul_of_nonneg_left off.2 denom.le,
      mul_nonneg denom.le quad.1]
  · have down : min 0 (L*D) ≤ k*D := by
      by_cases hD : 0 ≤ D
      · exact (min_le_left _ _).trans (mul_nonneg len.1 hD)
      · exact (min_le_right _ _).trans
          (mul_le_mul_of_nonpos_right len.2 (le_of_not_ge hD))
    nlinarith only [identity, down, mul_le_mul_of_nonneg_left quad.2 denom.le,
      mul_nonneg denom.le off.1]
  · rw [Int.modEq_iff_dvd]
    exact ⟨u, by ring⟩

/-- For each quotient, when the denominator is larger than the block,
there is at most one candidate offset in the block. -/
theorem unique_rank_for_quotient {A Q inv z L k : ℤ}
    (denom : L < Q) (range : 0 < k ∧ k ≤ L)
    (inverse : A*inv ≡ 1 [ZMOD Q]) (rank : z ≡ A*k [ZMOD Q]) :
    k = (z*inv) % Q := by
  have h₁ : z*inv ≡ (A*k)*inv [ZMOD Q] := rank.mul_right _
  have h₂ : (A*k)*inv ≡ k [ZMOD Q] := by
    convert inverse.mul_right k using 1 <;> ring
  have h := h₁.trans h₂
  change z*inv % Q = k % Q at h
  rw [Int.emod_eq_of_lt range.1.le (range.2.trans_lt denom)] at h
  exact h.symm

#print axioms interval_and_rank
#print axioms unique_rank_for_quotient

end OMA.S_mo_212985.PrimeBlockFilter
