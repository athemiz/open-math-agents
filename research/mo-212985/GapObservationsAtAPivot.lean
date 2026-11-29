import BaseDaProva

namespace OMA.S_mo_212985.GapObservations

open Progress

/-- Numerator of the two normalized upper-end overshoots. -/
noncomputable def weighted (t B p d m : ℤ) : ℤ :=
  d * B * (primes p - total t) + m * p * (others B - total t)

theorem necessary_remainder {t B p d m M : ℤ}
    (Bpos : 0 < B) (ppos : 0 < p) (d0 : 0 ≤ d) (m0 : 0 ≤ m)
    (lower : total t ≤ others B) (upper : total t ≤ primes p)
    (lowGap : others B - total t ≤ M * (B - t))
    (highGap : primes p - total t ≤ M * (t + 1)) :
    weighted t B p d m % (p*B) ≤ d*B*(M*(t+1)) + m*p*(M*(B-t)) := by
  have hi := mul_le_mul_of_nonneg_left highGap (mul_nonneg d0 Bpos.le)
  have lo := mul_le_mul_of_nonneg_left lowGap (mul_nonneg m0 ppos.le)
  have w0 : 0 ≤ weighted t B p d m :=
    add_nonneg (mul_nonneg (mul_nonneg d0 Bpos.le) (sub_nonneg.mpr upper))
      (mul_nonneg (mul_nonneg m0 ppos.le) (sub_nonneg.mpr lower))
  have remle : weighted t B p d m % (p*B) ≤ weighted t B p d m := by
    by_cases small : weighted t B p d m < p*B
    · rw [Int.emod_eq_of_lt w0 small]
    · exact (Int.emod_lt_of_pos _ (mul_pos ppos Bpos)).le.trans (le_of_not_gt small)
  exact remle.trans (add_le_add hi lo)

theorem a_gap_fails {t B p d m M : ℤ}
    (Bpos : 0 < B) (ppos : 0 < p) (d0 : 0 ≤ d) (m0 : 0 ≤ m)
    (lower : total t ≤ others B) (upper : total t ≤ primes p)
    (residue : d*B*(M*(t+1)) + m*p*(M*(B-t)) < weighted t B p d m % (p*B)) :
    M*(B-t) < others B - total t ∨ M*(t+1) < primes p - total t := by
  by_contra! contra
  exact (not_lt_of_ge (necessary_remainder Bpos ppos d0 m0 lower upper contra.1 contra.2)) residue

#print axioms necessary_remainder
#print axioms a_gap_fails

end OMA.S_mo_212985.GapObservations
