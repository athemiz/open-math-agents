import PesosDeSelberg
import CertificadoDezesseis
import CorteDoFatorMaior

namespace OMA.S_mo_212985.PrimitiveCofactor

open Progress

private theorem prime_sum_monotone : Monotone (fun n : ℕ => primes (n : ℤ)) :=
  monotone_nat_of_le_succ fun n => sub_nonneg.mp (LargeFactorCut.prime_increment_bounds n).1

private theorem prime_sum_nonneg (n : ℕ) : 0 ≤ primes (n : ℤ) :=
  (show primes (0 : ℤ) = 0 by decide) ▸ prime_sum_monotone (Nat.zero_le n)

/-- A value above the certified range requires both indices to be large. -/
theorem large_indices_of_hit {p b t : ℕ}
    (hitPrime : total (t : ℤ) = primes (p : ℤ))
    (hitOther : total (t : ℤ) = others (b : ℤ))
    (large : 8729068693022 < total (t : ℤ)) :
    2 ^ 24 < p ∧ 4000000 < b ∧ 1 ≤ t := by
  refine ⟨?_, ?_, ?_⟩
  · change 16777216 < p
    by_contra! small
    have lower := prime_sum_monotone small
    have anchor : (8729068693022 : ℤ) = primes (16777216 : ℤ) :=
      BitSieve.Certified.Sixteen.checked_endpoint.1
    change primes (p : ℤ) ≤ primes (16777216 : ℤ) at lower
    omega
  · by_contra! small
    have bound : (b : ℤ) ≤ 4000000 := by exact_mod_cast small
    have prod := mul_le_mul bound (show (b : ℤ) + 1 ≤ 4000001 by omega)
      (show 0 ≤ (b : ℤ) + 1 by positivity) (show (0 : ℤ) ≤ 4000000 by norm_num)
    nlinarith only [prod, twice_total b, partition (b : ℤ), prime_sum_nonneg b, hitOther, large]
  · by_contra! small
    have zero : t = 0 := by omega
    have tri : 2 * total (0 : ℤ) = 0 := by simpa using twice_total 0
    rw [zero] at large
    change 8729068693022 < total (0 : ℤ) at large
    omega

private theorem prime_index_gt_three_times {p t : ℕ} (hp : 2 ^ 23 ≤ p) (ht : 1 ≤ t)
    (hit : total (t : ℤ) = primes (p : ℤ)) : 3 * t + 1 < p := by
  have bound := TerminalBound.prime_sum_bound_two_pow_23 p hp
  by_contra! small
  have ord : (p : ℤ) ≤ 3 * (t : ℤ) + 1 := by exact_mod_cast small
  have square := mul_le_mul ord ord (Int.natCast_nonneg p)
    (show (0 : ℤ) ≤ 3 * (t : ℤ) + 1 by positivity)
  have tPos : (1 : ℤ) ≤ (t : ℤ) := by exact_mod_cast ht
  nlinarith only [bound, twice_total t, hit, square, tPos]

private theorem normalized_ratio {b g h J : ℕ}
    (hb : 4000000 ≤ b) (hg : 0 < g) (hh : 0 < h) (hj : h < J)
    (center : 2 * b + 1 = g * (h + J))
    (prod : 2 * primes (b : ℤ) = (g : ℤ)^2 * (h : ℤ) * (J : ℤ)) : 32 * h < J := by
  have centerZ : 2 * (b : ℤ) + 1 = (g : ℤ) * ((h : ℤ) + (J : ℤ)) := by
    exact_mod_cast center
  have bound := TerminalBound.prime_sum_bound_four_million b hb
  have scaled : (g : ℤ)^2 * (172 * (h : ℤ) * (J : ℤ)) <
      (g : ℤ)^2 * (5 * ((h : ℤ) + (J : ℤ))^2) := calc
    _ = 344 * primes (b : ℤ) := by nlinarith only [prod]
    _ ≤ 20 * (b : ℤ)^2 := by linarith only [bound]
    _ < 5 * (2 * (b : ℤ) + 1)^2 := by nlinarith only [Int.natCast_nonneg b]
    _ = _ := by rw [centerZ]; ring
  have gPos : (0 : ℤ) < (g : ℤ) := by exact_mod_cast hg
  have ratio := lt_of_mul_lt_mul_left scaled (pow_nonneg gPos.le 2)
  by_contra! small
  have smallZ : (J : ℤ) ≤ 32 * (h : ℤ) := by exact_mod_cast small
  have hjZ : (h : ℤ) < (J : ℤ) := by exact_mod_cast hj
  have hhZ : (0 : ℤ) < (h : ℤ) := by exact_mod_cast hh
  have sign : 0 ≤ (32 * (h : ℤ) - J) * (32 * (J : ℤ) - h) :=
    mul_nonneg (by omega) (by omega)
  nlinarith only [ratio, sign, mul_pos hhZ (hhZ.trans hjZ)]

/-- The four natural factors, with their common gcd removed. -/
structure NormalizedGeometry (p b t : ℕ) where
  g : ℕ
  h : ℕ
  J : ℕ
  D : ℕ
  E : ℕ
  g_eq : g = ((b - t).gcd (b + t + 1)).gcd ((p - t).gcd (p + t + 1))
  g_pos : 0 < g
  g_odd : Odd g
  h_pos : 0 < h
  h_eq : b - t = g * h
  J_eq : b + t + 1 = g * J
  D_eq : p - t = g * D
  E_eq : p + t + 1 = g * E
  lower_odd : Odd (h + J)
  upper_odd : Odd (D + E)
  primitive : (h.gcd J).gcd (D.gcd E) = 1
  j_large : 32 * h < J
  d_lower : J < h + D
  h_le_D : h ≤ D
  balance : h + E = J + D
  e_upper : E < 2 * D
  prime_product : 2 * (primes (b : ℤ)).toNat = g^2 * h * J
  nonprime_product : 2 * (others (p : ℤ)).toNat = g^2 * D * E

/-- The four-factor geometry for every coincidence above the certified value range. -/
theorem normalized_geometry_of_large_hit {p b t : ℕ}
    (hitPrime : total (t : ℤ) = primes (p : ℤ))
    (hitOther : total (t : ℤ) = others (b : ℤ))
    (large : 8729068693022 < total (t : ℤ)) : Nonempty (NormalizedGeometry p b t) := by
  obtain ⟨hp, hb, ht⟩ := large_indices_of_hit hitPrime hitOther large
  have p3 := prime_index_gt_three_times (p := p) (t := t) (by omega) ht hitPrime
  have tp : t ≤ p := by omega
  have primeFactor : 2 * primes (b : ℤ) = ((b : ℤ) - t) * (b + (t : ℤ) + 1) := by
    nlinarith only [partition (b : ℤ), twice_total b, twice_total t, hitOther]
  have otherFactor : 2 * others (p : ℤ) = ((p : ℤ) - t) * (p + (t : ℤ) + 1) := by
    nlinarith only [partition (p : ℤ), twice_total p, twice_total t, hitPrime]
  have primePos : 0 < primes (b : ℤ) := by
    have cmp := prime_sum_monotone (show 2 ≤ b by omega)
    have atTwo : primes (2 : ℤ) = 2 := by decide
    change primes (2 : ℤ) ≤ primes (b : ℤ) at cmp
    omega
  have tb : t < b := by
    by_contra! bad
    have nonpos : ((b : ℤ) - t) * (b + (t : ℤ) + 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by omega) (by positivity)
    omega
  let g := ((b - t).gcd (b + t + 1)).gcd ((p - t).gcd (p + t + 1))
  let h := (b - t) / g
  let J := (b + t + 1) / g
  let D := (p - t) / g
  let E := (p + t + 1) / g
  have g_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ (by omega))
  have g_dvd_lower : g ∣ (b - t).gcd (b + t + 1) := Nat.gcd_dvd_left _ _
  have g_dvd_upper : g ∣ (p - t).gcd (p + t + 1) := Nat.gcd_dvd_right _ _
  have h_eq : b - t = g * h := (Nat.mul_div_cancel' (g_dvd_lower.trans (Nat.gcd_dvd_left _ _))).symm
  have J_eq : b + t + 1 = g * J := (Nat.mul_div_cancel' (g_dvd_lower.trans (Nat.gcd_dvd_right _ _))).symm
  have D_eq : p - t = g * D := (Nat.mul_div_cancel' (g_dvd_upper.trans (Nat.gcd_dvd_left _ _))).symm
  have E_eq : p + t + 1 = g * E := (Nat.mul_div_cancel' (g_dvd_upper.trans (Nat.gcd_dvd_right _ _))).symm
  have h_pos : 0 < h := Nat.pos_of_mul_pos_left (h_eq ▸ Nat.sub_pos_of_lt tb)
  have hj : h < J := (Nat.mul_lt_mul_left g_pos).mp (by rw [← h_eq, ← J_eq]; omega)
  have lower_center : 2 * b + 1 = g * (h + J) := by
    rw [Nat.mul_add, ← h_eq, ← J_eq]
    omega
  have upper_center : 2 * p + 1 = g * (D + E) := by
    rw [Nat.mul_add, ← D_eq, ← E_eq]
    omega
  have lowerParity : Odd g ∧ Odd (h + J) := Nat.odd_mul.mp (by rw [← lower_center]; exact ⟨b, rfl⟩)
  have upperParity : Odd g ∧ Odd (D + E) := Nat.odd_mul.mp (by rw [← upper_center]; exact ⟨p, rfl⟩)
  have scaled_gcd : g = g * ((h.gcd J).gcd (D.gcd E)) := by
    calc
      g = ((g * h).gcd (g * J)).gcd ((g * D).gcd (g * E)) := by
        rw [← h_eq, ← J_eq, ← D_eq, ← E_eq]
      _ = _ := by simp only [Nat.gcd_mul_left]
  have primitive : (h.gcd J).gcd (D.gcd E) = 1 :=
    Nat.eq_of_mul_eq_mul_left g_pos (by simpa only [mul_one] using scaled_gcd.symm)
  have balance : h + E = J + D := by
    apply Nat.eq_of_mul_eq_mul_left g_pos
    rw [Nat.mul_add, Nat.mul_add, ← h_eq, ← J_eq, ← D_eq, ← E_eq]
    omega
  have d_lower : J < h + D := (Nat.mul_lt_mul_left g_pos).mp (by
    rw [Nat.mul_add, ← h_eq, ← J_eq, ← D_eq]
    omega)
  have hZ : ((b : ℤ) - t) = (g : ℤ) * (h : ℤ) := by
    rw [← Nat.cast_sub tb.le]
    exact_mod_cast h_eq
  have JZ : (b + (t : ℤ) + 1) = (g : ℤ) * (J : ℤ) := by exact_mod_cast J_eq
  have DZ : ((p : ℤ) - t) = (g : ℤ) * (D : ℤ) := by
    rw [← Nat.cast_sub tp]
    exact_mod_cast D_eq
  have EZ : (p + (t : ℤ) + 1) = (g : ℤ) * (E : ℤ) := by exact_mod_cast E_eq
  have primeZ : 2 * primes (b : ℤ) = (g : ℤ)^2 * (h : ℤ) * (J : ℤ) := by
    rw [primeFactor, hZ, JZ]
    ring
  have otherZ : 2 * others (p : ℤ) = (g : ℤ)^2 * (D : ℤ) * (E : ℤ) := by
    rw [otherFactor, DZ, EZ]
    ring
  have j_large := normalized_ratio hb.le g_pos h_pos hj lower_center primeZ
  have otherNonneg : 0 ≤ others (p : ℤ) := by
    have nonneg : 0 ≤ (g : ℤ)^2 * (D : ℤ) * (E : ℤ) := by positivity
    omega
  have prime_product : 2 * (primes (b : ℤ)).toNat = g^2 * h * J := by
    exact_mod_cast (show 2 * (↑(primes (b : ℤ)).toNat : ℤ) = (g : ℤ)^2 * (h : ℤ) * (J : ℤ) by
      rw [Int.toNat_of_nonneg primePos.le]
      exact primeZ)
  have nonprime_product : 2 * (others (p : ℤ)).toNat = g^2 * D * E := by
    exact_mod_cast (show 2 * (↑(others (p : ℤ)).toNat : ℤ) = (g : ℤ)^2 * (D : ℤ) * (E : ℤ) by
      rw [Int.toNat_of_nonneg otherNonneg]
      exact otherZ)
  exact ⟨{
    g := g
    h := h
    J := J
    D := D
    E := E
    g_eq := rfl
    g_pos := g_pos
    g_odd := lowerParity.1
    h_pos := h_pos
    h_eq := h_eq
    J_eq := J_eq
    D_eq := D_eq
    E_eq := E_eq
    lower_odd := lowerParity.2
    upper_odd := upperParity.2
    primitive := primitive
    j_large := j_large
    d_lower := d_lower
    h_le_D := by omega
    balance := balance
    e_upper := by omega
    prime_product := prime_product
    nonprime_product := nonprime_product }⟩

end OMA.S_mo_212985.PrimitiveCofactor

#print axioms OMA.S_mo_212985.PrimitiveCofactor.large_indices_of_hit
#print axioms OMA.S_mo_212985.PrimitiveCofactor.normalized_geometry_of_large_hit
