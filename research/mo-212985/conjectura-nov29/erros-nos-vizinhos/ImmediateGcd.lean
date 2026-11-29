import Mathlib

namespace OMA.S_mo_212985.ImmediateGcd

/-- With a positive overshoot at the first crossing, a prime dividing
the discrepancy at either adjacent prefix cannot divide that side's jump. -/
theorem radius_one {M e p q : ℕ} (pp : p.Prime) (pq : q.Prime)
    (ep : 0 < e) (small : e < p) (order : p < q) :
    ¬ M.Coprime ((p-e)*(q+e)) ↔
      ∃ d, d.Prime ∧ d ∣ M ∧ ((d ∣ p-e ∧ ¬ d ∣ p) ∨ (d ∣ q+e ∧ ¬ d ∣ q)) := by
  rw [Nat.Prime.not_coprime_iff_dvd]
  constructor
  · rintro ⟨d, prime, allowed, product⟩
    refine ⟨d, prime, allowed, ?_⟩
    rcases prime.dvd_mul.mp product with left | right
    · refine Or.inl ⟨left, ?_⟩
      intro same
      have eq := (Nat.prime_dvd_prime_iff_eq prime pp).mp same
      have bound := Nat.le_of_dvd (show 0 < p-e by omega) left
      omega
    · refine Or.inr ⟨right, ?_⟩
      intro same
      have eq := (Nat.prime_dvd_prime_iff_eq prime pq).mp same
      have de : d ∣ e := by simpa using Nat.dvd_sub right same
      have bound := Nat.le_of_dvd ep de
      omega
  · rintro ⟨d, prime, allowed, side⟩
    refine ⟨d, prime, allowed, prime.dvd_mul.mpr ?_⟩
    rcases side with left | right
    · exact Or.inl left.1
    · exact Or.inr right.1

/-- If the supposed center equals the target plus e, any shift of the
target that is zero mod d leaves e plus its signed neighbor increment. -/
theorem translate {d W e increment : ℤ} (allowed : d ∣ W) :
    d ∣ W+e+increment ↔ d ∣ e+increment := by
  rw [add_assoc]
  constructor
  · intro h
    have sub := dvd_sub h allowed
    simpa using sub
  · exact fun h => dvd_add allowed h

#print axioms radius_one
#print axioms translate

end OMA.S_mo_212985.ImmediateGcd
