import BaseDaProva

namespace OMA.S_mo_212985.FirstModulusWindow

open Progress

private theorem twice_total_sub (a b : ℕ) :
    2 * (total a - total b) = ((a : ℤ) - b) * ((a : ℤ) + b + 1) := by
  nlinarith only [twice_total a, twice_total b]

private theorem cutoff_unique {B a : ℕ} {target : ℤ}
    (lower : 0 ≤ total B - target) (upper : total B - target < (B : ℤ))
    (hit : total a = target) : a = B := by
  rcases lt_trichotomy a B with less | equal | greater
  · have gap : 0 ≤ (B : ℤ) - a - 1 := by omega
    have sum : 0 ≤ (B : ℤ) + a := by positivity
    have prod := mul_nonneg gap sum
    have diff := twice_total_sub B a
    exfalso
    nlinarith only [prod, diff, hit, upper]
  · exact equal
  · have gap : 0 < (a : ℤ) - B := by omega
    have sum : 0 < (a : ℤ) + B + 1 := by positivity
    have prod := mul_pos gap sum
    have diff := twice_total_sub a B
    exfalso
    linarith only [prod, diff, hit, lower]

/-- A single modular test forces both exact hits if the enclosing quadratic
bound is narrower than the modulus. The distance covers either side of B. -/
theorem eq_of_dvd_in_quadratic_window {p B n a : ℕ} {Y U : ℤ}
    (lower : 0 ≤ total B - (Y + U))
    (upper : total B - (Y + U) < (B : ℤ))
    (difference : total a - total n = U)
    (window : |(a : ℤ) - B| * (2 * (B : ℤ) + |(a : ℤ) - B| + 1)
        + 2 * (B : ℤ) - 2 < 2 * (p : ℤ))
    (modular : (p : ℤ) ∣ total n - Y) :
    a = B ∧ total n = Y ∧ total B = Y + U := by
  have sum_nonneg : 0 ≤ (a : ℤ) + B + 1 := by positivity
  have identity : 2 * |total a - total B| = |(a : ℤ) - B| * ((a : ℤ) + B + 1) := by
    have h := congrArg abs (twice_total_sub a B)
    simpa only [abs_mul, abs_of_nonneg (show (0 : ℤ) ≤ 2 by decide),
      abs_of_nonneg sum_nonneg] using h
  have size : (a : ℤ) + B + 1 ≤ 2 * (B : ℤ) + |(a : ℤ) - B| + 1 := by
    have := le_abs_self ((a : ℤ) - B)
    omega
  have product := mul_le_mul_of_nonneg_left size (abs_nonneg ((a : ℤ) - B))
  have radius : |total a - total B| + (B : ℤ) - 1 < (p : ℤ) := by
    linarith only [identity, product, window]
  have triangle := abs_add_le (total a - total B) (total B - (Y + U))
  rw [show total a - total B + (total B - (Y + U)) = total a - (Y + U) by ring,
    abs_of_nonneg lower] at triangle
  have small : |total a - (Y + U)| < (p : ℤ) := by omega
  have residue : (p : ℤ) ∣ total a - (Y + U) := by
    rwa [show total a - (Y + U) = total n - Y by linarith only [difference]]
  have exactHit : total a = Y + U := by
    by_contra bad
    have nonzero : total a - (Y + U) ≠ 0 := sub_ne_zero.mpr bad
    exact (not_lt_of_ge (Int.le_abs_of_dvd nonzero residue)) small
  have eq := cutoff_unique lower upper exactHit
  exact ⟨eq, by linarith only [exactHit, difference], eq ▸ exactHit⟩

/-- The convenient linear window. The bound p ≤ T(B) already entails
|a-B| ≤ B. -/
theorem eq_of_dvd_in_window {p B n a : ℕ} {Y U : ℤ}
    (p_le_triangle : (p : ℤ) ≤ total B)
    (lower : 0 ≤ total B - (Y + U))
    (upper : total B - (Y + U) < (B : ℤ))
    (difference : total a - total n = U)
    (window : (2 * (B : ℤ) + 1) * |(a : ℤ) - B| ≤ (p : ℤ) - B)
    (modular : (p : ℤ) ∣ total n - Y) :
    a = B ∧ total n = Y ∧ total B = Y + U := by
  have cap : (p : ℤ) - B ≤ (2 * (B : ℤ) + 1) * B := by
    nlinarith only [p_le_triangle, twice_total B, sq_nonneg (B : ℤ), Nat.cast_nonneg (α := ℤ) B]
  have positive : 0 < 2 * (B : ℤ) + 1 := by positivity
  have distance : |(a : ℤ) - B| ≤ B :=
    le_of_mul_le_mul_left (window.trans cap) positive
  have factor_bound : 2 * (B : ℤ) + |(a : ℤ) - B| + 1 ≤ 2 * (2 * (B : ℤ) + 1) := by
    have nonneg : 0 ≤ (B : ℤ) := by positivity
    omega
  have product := mul_le_mul_of_nonneg_left factor_bound (abs_nonneg ((a : ℤ) - B))
  apply eq_of_dvd_in_quadratic_window lower upper difference _ modular
  nlinarith only [product, window]

/-- The integer quotient is the radius of the convenient linear window. -/
theorem eq_of_dvd_in_quotient_window {p B n a : ℕ} {Y U : ℤ}
    (p_le_triangle : (p : ℤ) ≤ total B)
    (lower : 0 ≤ total B - (Y + U))
    (upper : total B - (Y + U) < (B : ℤ))
    (difference : total a - total n = U)
    (window : |(a : ℤ) - B| ≤ ((p : ℤ) - B) / (2 * (B : ℤ) + 1))
    (modular : (p : ℤ) ∣ total n - Y) :
    a = B ∧ total n = Y ∧ total B = Y + U := by
  have positive : 0 < 2 * (B : ℤ) + 1 := by positivity
  have linear := (Int.le_ediv_iff_mul_le positive).mp window
  exact eq_of_dvd_in_window p_le_triangle lower upper difference
    (by simpa only [mul_comm] using linear) modular

/-- The quartic test is exactly the first triangular congruence for
an odd prime that does not divide the index difference h. -/
theorem triangular_dvd_iff_quartic {p a n : ℕ} {Y U h : ℤ}
    (prime : p.Prime) (odd : p ≠ 2) (h_unit : ¬ (p : ℤ) ∣ h)
    (shift : h = (a : ℤ) - n) (difference : total a - total n = U) :
    ((p : ℤ) ∣ total n - Y) ↔
      ((p : ℤ) ∣ h ^ 4 - (8 * Y + 4 * U + 1) * h ^ 2 + 4 * U ^ 2) := by
  have hprod : h * ((a : ℤ) + n + 1) = 2 * U := by
    rw [shift]
    linarith only [twice_total_sub a n, difference]
  have hroot : 2 * U - h ^ 2 = h * (2 * (n : ℤ) + 1) := by
    have rearrange : (a : ℤ) = h + n := by omega
    rw [rearrange] at hprod
    nlinarith only [hprod]
  have identity : h ^ 4 - (8 * Y + 4 * U + 1) * h ^ 2 + 4 * U ^ 2 =
      (8 * h ^ 2) * (total n - Y) := by
    calc
      _ = (2 * U - h ^ 2) ^ 2 - (8 * Y + 1) * h ^ 2 := by ring
      _ = h ^ 2 * ((2 * (n : ℤ) + 1) ^ 2 - (8 * Y + 1)) := by rw [hroot]; ring
      _ = _ := by
        have hT : (2 * (n : ℤ) + 1) ^ 2 - (8 * Y + 1) = 8 * (total n - Y) := by
          nlinarith only [twice_total n]
        rw [hT]
        ring
  have pp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp prime
  have no_two : ¬ (p : ℤ) ∣ 2 := by
    intro hd
    have bound := Int.le_of_dvd (by decide : (0 : ℤ) < 2) hd
    have lo := prime.two_le
    omega
  have no_left : ¬ (p : ℤ) ∣ 8 * h ^ 2 := by
    intro hd
    rcases pp.dvd_mul.mp hd with hEight | hSquared
    · exact no_two (pp.dvd_of_dvd_pow (show (p : ℤ) ∣ (2 : ℤ) ^ 3 by norm_num; exact hEight))
    · exact h_unit (pp.dvd_of_dvd_pow hSquared)
  rw [identity]
  exact ⟨fun hd => dvd_mul_of_dvd_right hd _, fun hd => (pp.dvd_mul.mp hd).resolve_left no_left⟩

/-- The quartic and the larger quadratic window together certify exactness
using divisibility by the prime itself. -/
theorem eq_of_quartic_dvd_in_window {p B n a : ℕ} {Y U h : ℤ}
    (prime : p.Prime) (odd : p ≠ 2) (h_unit : ¬ (p : ℤ) ∣ h)
    (shift : h = (a : ℤ) - n)
    (lower : 0 ≤ total B - (Y + U))
    (upper : total B - (Y + U) < (B : ℤ))
    (difference : total a - total n = U)
    (window : |(a : ℤ) - B| * (2 * (B : ℤ) + |(a : ℤ) - B| + 1)
        + 2 * (B : ℤ) - 2 < 2 * (p : ℤ))
    (modular : (p : ℤ) ∣ h ^ 4 - (8 * Y + 4 * U + 1) * h ^ 2 + 4 * U ^ 2) :
    a = B ∧ total n = Y ∧ total B = Y + U :=
  eq_of_dvd_in_quadratic_window lower upper difference window
    ((triangular_dvd_iff_quartic prime odd h_unit shift difference).mpr modular)

end OMA.S_mo_212985.FirstModulusWindow
