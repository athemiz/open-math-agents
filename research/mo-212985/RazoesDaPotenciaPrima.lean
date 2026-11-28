import PotenciaPrimaNoUltimoPrimo
import CotaFinaDaRoda

namespace OMA.S_mo_212985.TerminalPrimePower

/-- Exact forms of the factors when their half-product is a prime power
and their ratio is in the interval `(1,3)`. -/
theorem prime_power_close_factor_shapes {low high value r k : ℕ}
    (low_large : 2 < low) (order : low < high) (close : high < 3 * low)
    (parity : (Even low ∧ Odd high) ∨ (Odd low ∧ Even high))
    (product : 2 * value = low * high) (hr : r.Prime) (power : value = r ^ k) :
    (r = 3 ∧ ∃ i : ℕ, low = 2 * 3 ^ i ∧ high = 3 ^ (i + 1)) ∨
    (∃ i : ℕ, low = r ^ i ∧ high = 2 * r ^ i) ∨
    (r = 5 ∧ ∃ i : ℕ, low = 2 * 5 ^ i ∧ high = 5 ^ (i + 1)) := by
  have factors : low * high = 2 * r ^ k := by rw [← power, product]
  rcases parity with ⟨elow, ohigh⟩ | ⟨olow, ehigh⟩
  · obtain ⟨i, j, hl, hh, r3⟩ := even_odd_factors_of_prime_power elow ohigh
      (low_large.trans order) hr factors
    have lt : i < j := by
      by_contra! bad
      have pows := Nat.pow_le_pow_right hr.pos bad
      omega
    have le : j ≤ i + 1 := by
      by_contra! bad
      have step : 3 * r ^ i ≤ r ^ (i + 1) := three_mul_pow_le r3 (by omega)
      have second := three_mul_pow_le r3 bad
      omega
    have j_eq : j = i + 1 := by omega
    subst j
    have rlt : r < 6 := by
      by_contra! bad
      have prod := Nat.mul_le_mul_left (r ^ i) bad
      rw [pow_succ] at hh
      omega
    have choices : r = 3 ∨ r = 4 ∨ r = 5 := by omega
    rcases choices with rfl | rfl | rfl
    · exact Or.inl ⟨rfl, i, hl, hh⟩
    · exact ((by decide : ¬Nat.Prime 4) hr).elim
    · exact Or.inr (Or.inr ⟨rfl, i, hl, hh⟩)
  · obtain ⟨i, j, hh, hl, r3⟩ := even_odd_factors_of_prime_power ehigh olow low_large hr
      (by simpa only [Nat.mul_comm high low] using factors)
    have jle : j ≤ i := by
      by_contra! bad
      have powerGap := three_mul_pow_le r3 bad
      omega
    have ile : i ≤ j := by
      by_contra! bad
      have powerGap := three_mul_pow_le r3 bad
      omega
    have j_eq : j = i := Nat.le_antisymm jle ile
    subst j
    exact Or.inr (Or.inl ⟨i, hl, hh⟩)

/-- The only ratios are `3/2`, `2`, and `5/2`. -/
theorem prime_power_close_factor_ratios {low high value r k : ℕ}
    (low_large : 2 < low) (order : low < high) (close : high < 3 * low)
    (parity : (Even low ∧ Odd high) ∨ (Odd low ∧ Even high))
    (product : 2 * value = low * high) (hr : r.Prime) (power : value = r ^ k) :
    (r = 3 ∧ 2 * high = 3 * low) ∨ high = 2 * low ∨ (r = 5 ∧ 2 * high = 5 * low) := by
  rcases prime_power_close_factor_shapes low_large order close parity product hr power with
    ⟨r3, i, hlo, hhi⟩ | ⟨i, hlo, hhi⟩ | ⟨r5, i, hlo, hhi⟩
  · exact Or.inl ⟨r3, by rw [hhi, hlo, pow_succ]; ring⟩
  · exact Or.inr (Or.inl (by rw [hhi, hlo]))
  · exact Or.inr (Or.inr ⟨r5, by rw [hhi, hlo, pow_succ]; ring⟩)

open Progress

private theorem twice_index_lt {p t : ℕ} (large : 1000 ≤ p)
    (hit : total (t : ℤ) = primes (p : ℤ)) : 2 * t < p := by
  have bound := TerminalBound.wheel_bound_1000 p large
  by_contra! contrary
  have hp : (p : ℤ) ≤ 2 * (t : ℤ) := by exact_mod_cast contrary
  have squares := mul_le_mul hp hp (by positivity) (by positivity)
  have tpos : 0 < (t : ℤ) := by omega
  have sqPos := mul_pos tpos tpos
  nlinarith only [squares, bound, twice_total t, hit, tpos, sqPos]

/-- For a triangular prime prefix at an index `p ≥ 1000`, a prime-power
nonprime sum confines the indices to three exact linear relations. -/
theorem terminal_prime_power_index_trichotomy {p t r k : ℕ} (large : 1000 ≤ p)
    (hit : total (t : ℤ) = primes (p : ℤ)) (hr : r.Prime)
    (power : others (p : ℤ) = (r : ℤ) ^ k) :
    (r = 3 ∧ p = 5 * t + 2) ∨ p = 3 * t + 1 ∨ (r = 5 ∧ 3 * p = 7 * t + 2) := by
  have index := twice_index_lt large hit
  have htp : t ≤ p := by omega
  have product : (2 : ℤ) * (r : ℤ) ^ k = ((p - t : ℕ) : ℤ) * ((p + t + 1 : ℕ) : ℤ) := by
    rw [← power, Nat.cast_sub htp, Nat.cast_add, Nat.cast_add, Nat.cast_one]
    nlinarith only [twice_total p, twice_total t, partition (p : ℤ), hit]
  have product_nat : 2 * r ^ k = (p - t) * (p + t + 1) := by exact_mod_cast product
  have trio := prime_power_close_factor_ratios (by omega) (by omega) (by omega)
    (opposite_parity htp) product_nat hr rfl
  rcases trio with ⟨r3, eq⟩ | eq | ⟨r5, eq⟩
  · exact Or.inl ⟨r3, by omega⟩
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr ⟨r5, by omega⟩)

end OMA.S_mo_212985.TerminalPrimePower

#print axioms OMA.S_mo_212985.TerminalPrimePower.prime_power_close_factor_shapes
#print axioms OMA.S_mo_212985.TerminalPrimePower.prime_power_close_factor_ratios
#print axioms OMA.S_mo_212985.TerminalPrimePower.terminal_prime_power_index_trichotomy
