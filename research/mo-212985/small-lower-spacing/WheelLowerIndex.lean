import CotaFinaDaRoda

namespace OMA.S_mo_212985.LowerPairSpacing.WheelLowerIndex

open Progress

/-- A strengthened bound for the prime mass at lower indices beyond one million. -/
theorem prime_mass_1045 {b : ℕ} (hb : 1000000 ≤ b) :
    2000 * primes (b : ℤ) ≤ 209 * (b : ℤ)^2 := by
  have wheel := TerminalBound.wheel_mass_bound b (by omega)
  have large : (1000000 : ℤ) ≤ b := by exact_mod_cast hb
  have scale := mul_nonneg (sub_nonneg.mpr large) (Nat.cast_nonneg b : (0 : ℤ) ≤ b)
  have absorb : 462000 * (b : ℤ) + 4312000 ≤ 93 * (b : ℤ)^2 := by
    nlinarith only [large, scale]
  nlinarith only [wheel, absorb]

/-- Beyond the first thousand lower indices, a lower equality has `t > 0.88 b`. -/
theorem lower_index_88 {b t : ℕ} (hb : 1000 ≤ b)
    (pair : total (t : ℤ) = others (b : ℤ)) : 88 * b < 100 * t := by
  by_contra! bad
  have badZ : 100 * (t : ℤ) ≤ 88 * (b : ℤ) := by exact_mod_cast bad
  have step : 100 * ((t : ℤ) + 1) ≤ 88 * (b : ℤ) + 100 := by linarith only [badZ]
  have product := mul_le_mul badZ step (by positivity : 0 ≤ 100 * ((t : ℤ) + 1))
    (by positivity : 0 ≤ 88 * (b : ℤ))
  have bound := TerminalBound.wheel_bound_1000 b hb
  have positive : (0 : ℤ) < b := by exact_mod_cast (show 0 < b by omega)
  nlinarith only [pair, partition (b : ℤ), twice_total b, twice_total t,
    product, bound, positive, sq_nonneg (b : ℤ)]

/-- The stronger wheel bound at one million gives `t > 0.889 b`. -/
theorem lower_index_889 {b t : ℕ} (hb : 1000000 ≤ b)
    (pair : total (t : ℤ) = others (b : ℤ)) : 889 * b < 1000 * t := by
  by_contra! bad
  have badZ : 1000 * (t : ℤ) ≤ 889 * (b : ℤ) := by exact_mod_cast bad
  have step : 1000 * ((t : ℤ) + 1) ≤ 889 * (b : ℤ) + 1000 := by linarith only [badZ]
  have product := mul_le_mul badZ step (by positivity : 0 ≤ 1000 * ((t : ℤ) + 1))
    (by positivity : 0 ≤ 889 * (b : ℤ))
  have bound := prime_mass_1045 hb
  have positive : (0 : ℤ) < b := by exact_mod_cast (show 0 < b by omega)
  nlinarith only [pair, partition (b : ℤ), twice_total b, twice_total t,
    product, bound, positive, sq_nonneg (b : ℤ)]

#print axioms prime_mass_1045
#print axioms lower_index_88
#print axioms lower_index_889

end OMA.S_mo_212985.LowerPairSpacing.WheelLowerIndex
