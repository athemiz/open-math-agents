import Mathlib

namespace OMA.S_mo_212985.LargeEndpointFactors

/-- The same prime can occur on both sides of a translated pair of
consecutive factors only if it divides the shift, or a neighbor of it. -/
theorem shared_prime {q t b h : ℕ} (prime : q.Prime) (shift : b = t+h)
    (positive : 1 < h) (left : q ∣ t*(t+1)) (right : q ∣ b*(b+1)) :
    (q ∣ h-1 ∨ q ∣ h ∨ q ∣ h+1) ∧ q ≤ h+1 := by
  have cases : q ∣ h-1 ∨ q ∣ h ∨ q ∣ h+1 := by
    rcases prime.dvd_mul.mp left with t0 | t1 <;>
      rcases prime.dvd_mul.mp right with b0 | b1
    · have e : b-t=h := by omega
      exact Or.inr (Or.inl (e ▸ Nat.dvd_sub b0 t0))
    · have e : b+1-t=h+1 := by omega
      exact Or.inr (Or.inr (e ▸ Nat.dvd_sub b1 t0))
    · have e : b-(t+1)=h-1 := by omega
      exact Or.inl (e ▸ Nat.dvd_sub b0 t1)
    · have e : b+1-(t+1)=h := by omega
      exact Or.inr (Or.inl (e ▸ Nat.dvd_sub b1 t1))
  refine ⟨cases, ?_⟩
  rcases cases with minus | center | plus
  · have le : q ≤ h-1 := Nat.le_of_dvd (by omega) minus
    omega
  · have le : q ≤ h := Nat.le_of_dvd (by omega) center
    omega
  · exact Nat.le_of_dvd (by omega) plus

/-- If each triangular mass has a prime above 97 and their difference
has none, the two masses have distinct prime divisors of size at least 101. -/
theorem distinct_large_primes {Y U : ℕ}
    (left : ∃ q, q.Prime ∧ 97 < q ∧ q ∣ Y)
    (right : ∃ r, r.Prime ∧ 97 < r ∧ r ∣ Y+U)
    (common : ∀ q, q.Prime → q ∣ Y → q ∣ U → q ≤ 97) :
    ∃ q r, q.Prime ∧ r.Prime ∧ 101 ≤ q ∧ 101 ≤ r ∧ q ≠ r ∧ q ∣ Y ∧ r ∣ Y+U := by
  have jump (p : ℕ) (prime : p.Prime) (large : 97 < p) : 101 ≤ p := by
    by_contra! small
    interval_cases p <;> norm_num at prime
  obtain ⟨q, pq, lq, qy⟩ := left
  obtain ⟨r, pr, lr, rs⟩ := right
  refine ⟨q, r, pq, pr, jump _ pq lq, jump _ pr lr, ?_, qy, rs⟩
  rintro rfl
  have qu : q ∣ U := by simpa using Nat.dvd_sub rs qy
  exact (Nat.not_le_of_lt lq) (common q pq qy qu)

#print axioms shared_prime
#print axioms distinct_large_primes

end OMA.S_mo_212985.LargeEndpointFactors
