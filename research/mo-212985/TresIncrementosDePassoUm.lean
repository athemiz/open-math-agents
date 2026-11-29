import ColinearidadeNosTresIndices

namespace OMA.S_mo_212985.UnitRankStep

open BilateralReturn ThreeIndexCollinearity

private theorem prime_mod_two {p : ℕ} (prime : p.Prime) (not_two : p ≠ 2) :
    (p : ℤ) ≡ 1 [ZMOD 2] := by
  have odd := prime.eq_two_or_odd.resolve_left not_two
  change (p : ℤ) % 2 = 1 % 2
  omega

private theorem natAbs_ne_one {x : ℤ} (nonneg : 0 ≤ x) (not_one : x ≠ 1) : x.natAbs ≠ 1 := by
  intro one
  apply not_one
  calc
    x = |x| := (abs_of_nonneg nonneg).symm
    _ = (x.natAbs : ℤ) := (Int.natCast_natAbs x).symm
    _ = 1 := by simp [one]

/-- Classification from the increments alone. The primality and oddness of the
    two increments suffice, with no rank adjacency hypothesis. -/
theorem classify_prime_increments {t m : ℤ} {p q : ℕ} (t0 : 0 ≤ t) (m0 : 0 < m)
    (p_eq : (p : ℤ) = Progress.total (t + m) - Progress.total t)
    (q_eq : (q : ℤ) = Progress.total (t + 2 * m) - Progress.total (t + m))
    (p_prime : p.Prime) (q_prime : q.Prime) (p_odd : p ≠ 2) (q_odd : q ≠ 2) :
    m = 2 ∧ (p : ℤ) = 2 * t + 3 ∧ q = p + 4 := by
  have tm0 : 0 ≤ t + m := by omega
  have tm20 : 0 ≤ t + 2 * m := by omega
  have pmod := prime_mod_two p_prime p_odd
  have qmod := prime_mod_two q_prime q_odd
  rw [p_eq] at pmod
  rw [q_eq] at qmod
  have even := (equally_spaced_hit_parity t0 tm0 tm20 pmod qmod).1
  obtain ⟨a, ha⟩ := even_iff_two_dvd.mp even
  have a0 : 0 < a := by omega
  have curvature : H m = a * (m + 1) := by
    have product : 2 * H m = (2 * a) * (m + 1) := by rw [twice_H, ← ha]
    linarith only [product]
  have factor : (p : ℤ) = a * (2 * t + m + 1) := by
    rw [p_eq, total_displacement t m t0 tm0, curvature, ha]
    ring
  have a1 : a = 1 := by
    by_contra a_ne
    have other : 1 < 2 * t + m + 1 := by omega
    exact (Int.not_prime_of_int_mul (natAbs_ne_one a0.le a_ne)
      (natAbs_ne_one (by omega) (ne_of_gt other)) factor.symm) p_prime
  have m2 : m = 2 := by omega
  have pvalue : (p : ℤ) = 2 * t + 3 := by rw [factor, a1, m2]; ring
  have moment := triangular_moment (a := 1) (b := 2) (m := m)
    (Sa := Progress.total (t + m)) t0 (by simpa only [one_mul] using tm0) tm20
    rfl (by rw [one_mul]) rfl
  norm_num [m2] at moment p_eq q_eq
  have qvalue : (q : ℤ) = (p : ℤ) + 4 := by linarith only [moment, p_eq, q_eq]
  exact ⟨m2, pvalue, by exact_mod_cast qvalue⟩

/-- Two equal-length nonprime blocks with the stated signed curvature and
    nonnegative excesses have rigid parameters at a prime gap of four. -/
theorem classify_block_equations {t B n p q Eminus Eplus : ℤ}
    (n0 : 0 < n) (n_ne : n ≠ 1) (Eminus0 : 0 ≤ Eminus) (Eplus0 : 0 ≤ Eplus)
    (pvalue : p = 2 * t + 3) (qvalue : q = p + 4)
    (lower : p = n * B - H (n - 1) - Eminus) (upper : q = n * B + H n + Eplus) :
    n = 2 ∧ Eminus = 0 ∧ Eplus = 0 ∧ B = t + 2 := by
  have adjacent_curvature : H (n - 1) + H n = n ^ 2 := by
    linarith only [twice_H (n - 1), twice_H n]
  have gap : n ^ 2 + Eminus + Eplus = 4 := by
    linarith only [qvalue, lower, upper, adjacent_curvature]
  have n2 : n = 2 := by
    by_contra ne
    have positive := mul_pos (show 0 < n - 2 by omega) (show 0 < n + 2 by omega)
    nlinarith only [gap, Eminus0, Eplus0, positive]
  rw [n2] at gap
  have excess : Eminus = 0 ∧ Eplus = 0 := ⟨by omega, by omega⟩
  norm_num [n2, H, excess.1] at lower
  exact ⟨n2, excess.1, excess.2, by omega⟩

#print axioms classify_prime_increments
#print axioms classify_block_equations

end OMA.S_mo_212985.UnitRankStep
