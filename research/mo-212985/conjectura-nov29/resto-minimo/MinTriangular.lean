import BaseDaProva

namespace OMA.S_mo_212985.MinTriangular

open Progress

/-- If the larger gap factor is prime or twice a prime, the triangular value
at the lower endpoint has no congruent triangular value at a smaller index. -/
theorem no_triangular_remainder {h J U t r q : ℕ}
    (hh : 2 ≤ h) (hlarge : 3 * h < J) (hindex : J = 2 * t + h + 1)
    (hmass : 2 * U = h * J) (hq : q.Prime) (hshape : J = q ∨ J = 2 * q)
    (hr : r < t) :
    ¬ ((U : ℤ) ∣ total (t : ℤ) - total (r : ℤ)) := by
  rintro ⟨k, hk⟩
  have hmass' : 2 * (U : ℤ) = (h : ℤ) * J := by exact_mod_cast hmass
  have hgap : ((t : ℤ) - r) * ((t : ℤ) + r + 1) = (h : ℤ) * J * k := by
    calc
      _ = 2 * (total (t : ℤ) - total (r : ℤ)) := by
        nlinarith only [twice_total t, twice_total r]
      _ = (h : ℤ) * J * k := by rw [hk, ← mul_assoc, hmass']
  have hqJ : (q : ℤ) ∣ (J : ℤ) := by
    rcases hshape with hsingle | hdouble
    · rw [hsingle]
    · rw [hdouble, Nat.cast_mul, Nat.cast_ofNat]
      exact dvd_mul_left _ _
  have hJgap : (J : ℤ) ∣ ((t : ℤ) - r) * ((t : ℤ) + r + 1) :=
    ⟨(h : ℤ) * k, hgap.trans (by ring)⟩
  have htq : t < q := by
    rcases hshape with hsingle | hdouble <;> omega
  have hleft : ¬ ((q : ℤ) ∣ (t : ℤ) - r) := by
    intro hd
    have hlo := Int.le_of_dvd (by omega : 0 < (t : ℤ) - r) hd
    omega
  have hright : (q : ℤ) ∣ (t : ℤ) + r + 1 :=
    ((Nat.prime_iff_prime_int.mp hq).dvd_mul.mp (hqJ.trans hJgap)).resolve_left hleft
  rcases hshape with hsingle | hdouble
  · have hlo := Int.le_of_dvd (by positivity : 0 < (t : ℤ) + r + 1) hright
    omega
  · have hqpos : 0 < (q : ℤ) := by exact_mod_cast hq.pos
    obtain ⟨m, hm⟩ := hright
    have hmpos : 0 < m := by
      apply (mul_pos_iff_of_pos_left hqpos).mp
      rw [← hm]
      positivity
    have hmlt : m < 2 := by
      apply (mul_lt_mul_iff_right₀ hqpos).mp
      rw [← hm]
      omega
    have hrise : (t : ℤ) + r + 1 = q := by
      rw [show m = 1 by omega, mul_one] at hm
      exact hm
    have hdouble' : (J : ℤ) = 2 * q := by exact_mod_cast hdouble
    rw [hrise, hdouble'] at hgap
    have hc := mul_right_cancel₀ hqpos.ne'
      (hgap.trans (by ring : (h : ℤ) * (2 * q) * k = (2 * h * k) * q))
    have hqmul : (q : ℤ) = (h : ℤ) * (2 * k + 1) := by
      have hc' : (q : ℤ) = ((t : ℤ) - r) + h := by omega
      calc
        _ = ((t : ℤ) - r) + h := hc'
        _ = (h : ℤ) * (2 * k + 1) := by rw [hc]; ring
    have hd : h ∣ q := by
      exact_mod_cast (show (h : ℤ) ∣ (q : ℤ) from ⟨2 * k + 1, hqmul⟩)
    have heq := (Nat.dvd_prime_two_le hq hh).mp hd
    omega

/-- Either nontrivial factor of a product of two primes is prime. -/
theorem prime_of_nontrivial_semiprime_factor {a b M N : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hM : M.Prime) (hN : N.Prime)
    (hproduct : a * b = M * N) : b.Prime := by
  have hMdvd : M ∣ a * b := by
    rw [hproduct]
    exact dvd_mul_right _ _
  rcases hM.dvd_mul.mp hMdvd with ⟨c, hac⟩ | ⟨c, hbc⟩
  · have hcb : c * b = N := by
      apply mul_left_cancel₀ hM.ne_zero
      simpa only [hac, mul_assoc] using hproduct
    have hbN : b ∣ N := ⟨c, by rw [← hcb, mul_comm]⟩
    rw [(Nat.dvd_prime_two_le hN hb).mp hbN]
    exact hN
  · have hac : a * c = N := by
      apply mul_left_cancel₀ hM.ne_zero
      calc
        M * (a * c) = a * b := by rw [hbc]; ring
        _ = M * N := hproduct
    have haN : a = N := (Nat.dvd_prime_two_le hN ha).mp ⟨c, hac.symm⟩
    have hc : c = 1 := by
      apply mul_left_cancel₀ hN.ne_zero
      simpa only [haN, mul_one] using hac
    simpa only [hbc, hc, mul_one] using hM

/-- Dividing the even factor of `h * J` by two leaves two nontrivial
factors of the semiprime `U`. -/
theorem large_factor_semiprime {h J U M N : ℕ}
    (hparity : h % 2 ≠ J % 2) (hh : 2 < h) (hlarge : 3 * h < J)
    (hmass : 2 * U = h * J) (hU : U = M * N) (hM : M.Prime) (hN : N.Prime) :
    ∃ q : ℕ, q.Prime ∧ (J = q ∨ J = 2 * q) := by
  by_cases heven : h % 2 = 0
  · have hd : h = 2 * (h / 2) := by omega
    have hproduct : (h / 2) * J = M * N := by
      apply mul_left_cancel₀ (by decide : (2 : ℕ) ≠ 0)
      calc
        2 * ((h / 2) * J) = h * J := by rw [← mul_assoc, ← hd]
        _ = 2 * (M * N) := by rw [← hmass, hU]
    exact ⟨J, prime_of_nontrivial_semiprime_factor (by omega) (by omega) hM hN hproduct,
      Or.inl rfl⟩
  · have hd : J = 2 * (J / 2) := by omega
    have hproduct : h * (J / 2) = M * N := by
      apply mul_left_cancel₀ (by decide : (2 : ℕ) ≠ 0)
      calc
        2 * (h * (J / 2)) = h * (2 * (J / 2)) := by ring
        _ = h * J := by rw [← hd]
        _ = 2 * (M * N) := by rw [← hmass, hU]
    exact ⟨J / 2, prime_of_nontrivial_semiprime_factor (by omega) (by omega) hM hN hproduct,
      Or.inr hd⟩

/-- For a semiprime modulus, a gap strictly greater than two excludes all
congruent triangular values at smaller indices under the given gap bounds. -/
theorem no_triangular_remainder_semiprime {h J U t r M N : ℕ}
    (hh : 2 < h) (hlarge : 3 * h < J) (hindex : J = 2 * t + h + 1)
    (hmass : 2 * U = h * J) (hU : U = M * N) (hM : M.Prime) (hN : N.Prime)
    (hr : r < t) :
    ¬ ((U : ℤ) ∣ total (t : ℤ) - total (r : ℤ)) := by
  have hparity : h % 2 ≠ J % 2 := by omega
  obtain ⟨q, hq, hshape⟩ := large_factor_semiprime hparity hh hlarge hmass hU hM hN
  exact no_triangular_remainder hh.le hlarge hindex hmass hq hshape hr

#print axioms no_triangular_remainder
#print axioms large_factor_semiprime
#print axioms no_triangular_remainder_semiprime

end OMA.S_mo_212985.MinTriangular
