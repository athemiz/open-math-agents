import PotenciaPrimaNoUltimoPrimo

namespace OMA.S_mo_212985.TerminalPrimePower

private theorem factors_of_two_pow_mul_prime_pow {e o a r k : ℕ} (ho : Odd o) (hr : r.Prime)
    (product : e * o = 2 ^ (a + 1) * r ^ k) :
    ∃ i j : ℕ, i + j = k ∧ e = 2 ^ (a + 1) * r ^ i ∧ o = r ^ j := by
  have divisor : o ∣ 2 ^ (a + 1) * r ^ k := ⟨e, by simpa only [Nat.mul_comm] using product.symm⟩
  have oddDivisor : o ∣ r ^ k := (ho.coprime_two_right.pow_right (a + 1)).dvd_of_dvd_mul_left divisor
  obtain ⟨j, upper, oddEq⟩ := (Nat.dvd_prime_pow hr).mp oddDivisor
  let i := k - j
  have exponent : i + j = k := Nat.sub_add_cancel upper
  have evenEq : e * r ^ j = (2 ^ (a + 1) * r ^ i) * r ^ j := by
    rw [Nat.mul_assoc, ← pow_add, exponent, ← oddEq]
    exact product
  exact ⟨i, j, exponent, Nat.eq_of_mul_eq_mul_right (pow_pos hr.pos j) evenEq, oddEq⟩

private theorem odd_base_of_pow_mod_four {r j : ℕ} (odd : Odd r)
    (power : r ^ j % 4 = 3) : r % 4 = 3 ∧ Odd j := by
  have oddMod := Nat.odd_iff.mp odd
  have base : r % 4 = 3 := by
    by_contra! bad
    have one : r % 4 = 1 := by omega
    have powerMod := Nat.pow_mod r j 4
    rw [one, one_pow] at powerMod
    omega
  refine ⟨base, ?_⟩
  by_contra! bad
  obtain ⟨h, half⟩ := (Nat.not_odd_iff_even.mp bad).two_dvd
  have square : r ^ 2 % 4 = 1 := by
    rw [Nat.pow_mod r 2 4, base]
  rw [half, pow_mul, Nat.pow_mod (r ^ 2) h 4, square, one_pow] at power
  omega

open Progress

/-- The centered-index identities forced by a power of two times a power
of an odd prime in the nonprime sum at a triangular prime prefix. -/
theorem terminal_two_pow_odd_prime_structure {p t a r k : ℕ} (pp : p.Prime) (ht : 1 ≤ t)
    (gap : 4 * t + 1 < p) (ha : 1 ≤ a) (hr : r.Prime) (odd : Odd r)
    (hit : total (t : ℤ) = primes (p : ℤ))
    (power : others (p : ℤ) = (2 : ℤ) ^ a * (r : ℤ) ^ k) :
    ∃ i d : ℕ,
      let Q := 2 ^ (a + 1)
      let v := r ^ d
      0 < d ∧ k = 2 * i + d ∧ 4 ∣ Q ∧ r % 4 = 3 ∧ Odd (i + d) ∧
        2 * p + 1 = (Q + v) * r ^ i ∧ 2 * t + 1 = Nat.dist Q v * r ^ i ∧
        4 * Nat.dist Q v < Q + v := by
  let Q : ℕ := 2 ^ (a + 1)
  have Qpos : 0 < Q := Nat.pow_pos (by decide)
  have divisible : 4 ∣ Q := Nat.pow_dvd_pow 2 (show 2 ≤ a + 1 by omega)
  have Qlarge : 4 ≤ Q := Nat.le_of_dvd Qpos divisible
  have htp : t ≤ p := by omega
  have productZ : ((p - t : ℕ) : ℤ) * ((p + t + 1 : ℕ) : ℤ) =
      (2 : ℤ) ^ (a + 1) * (r : ℤ) ^ k := by
    rw [Nat.cast_sub htp, Nat.cast_add, Nat.cast_add, Nat.cast_one, pow_succ]
    nlinarith only [twice_total p, twice_total t, partition (p : ℤ), hit, power]
  have product : (p - t) * (p + t + 1) = 2 ^ (a + 1) * r ^ k := by exact_mod_cast productZ
  have forms : ∃ i j : ℕ, i + j = k ∧
      (((p - t) = Q * r ^ i ∧ (p + t + 1) = r ^ j) ∨
       ((p - t) = r ^ j ∧ (p + t + 1) = Q * r ^ i)) := by
    rcases opposite_parity htp with ⟨_, h⟩ | ⟨h, _⟩
    · obtain ⟨i, j, eq, evenEq, oddEq⟩ := factors_of_two_pow_mul_prime_pow h hr product
      exact ⟨i, j, eq, Or.inl ⟨evenEq, oddEq⟩⟩
    · have swapped : (p + t + 1) * (p - t) = 2 ^ (a + 1) * r ^ k :=
        (Nat.mul_comm _ _).trans product
      obtain ⟨i, j, eq, evenEq, oddEq⟩ := factors_of_two_pow_mul_prime_pow h hr swapped
      exact ⟨i, j, eq, Or.inr ⟨oddEq, evenEq⟩⟩
  obtain ⟨i, j, exponent, orientation⟩ := forms
  have increasing : p - t < p + t + 1 := by omega
  have twice : p + t + 1 < 2 * (p - t) := by omega
  have oddLarger : i < j := by
    by_contra! contrary
    have small := Nat.pow_le_pow_right hr.pos contrary
    have big := Nat.mul_le_mul_right (r ^ i) Qlarge
    rcases orientation with ⟨low, high⟩ | ⟨low, high⟩ <;> omega
  let d := j - i
  let v := r ^ d
  have dpos : 0 < d := by dsimp [d]; omega
  have jEq : i + d = j := by dsimp [d]; omega
  have oddFactor : r ^ j = v * r ^ i := by
    dsimp [v]
    rw [Nat.mul_comm, ← pow_add, jEq]
  rw [oddFactor] at orientation
  have centerSum : 2 * p + 1 = (Q + v) * r ^ i := by
    rw [Nat.add_mul]
    rcases orientation with ⟨low, high⟩ | ⟨low, high⟩ <;> omega
  have centerDifference : 2 * t + 1 = Nat.dist Q v * r ^ i := by
    rw [← Nat.dist_mul_right]
    rcases orientation with ⟨low, high⟩ | ⟨low, high⟩
    · rw [← low, ← high, Nat.dist_eq_sub_of_le increasing.le]
      omega
    · rw [← low, ← high, Nat.dist_eq_sub_of_le_right increasing.le]
      omega
  have centerGap : 4 * (2 * t + 1) < 2 * p + 1 := by omega
  rw [centerDifference, centerSum, ← Nat.mul_assoc] at centerGap
  have close : 4 * Nat.dist Q v < Q + v := by
    by_contra! bad
    exact (not_le_of_gt centerGap) (Nat.mul_le_mul_right (r ^ i) bad)
  have primeOdd := pp.odd_of_ne_two (by omega : p ≠ 2)
  have centerMod : (2 * p + 1) % 4 = 3 := by
    have rem := Nat.odd_iff.mp primeOdd
    omega
  have modPower : r ^ j % 4 = 3 := calc
    r ^ j % 4 = ((Q + v) * r ^ i) % 4 := by
      rw [oddFactor, Nat.add_mul, Nat.add_mod (Q * r ^ i),
        Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left divisible _), zero_add, Nat.mod_mod]
    _ = 3 := by rw [← centerSum, centerMod]
  obtain ⟨residue, oddExponent⟩ := odd_base_of_pow_mod_four odd modPower
  exact ⟨i, d, dpos, by omega, divisible, residue, by simpa only [jEq] using oddExponent,
    centerSum, centerDifference, close⟩

end OMA.S_mo_212985.TerminalPrimePower

#print axioms OMA.S_mo_212985.TerminalPrimePower.terminal_two_pow_odd_prime_structure
