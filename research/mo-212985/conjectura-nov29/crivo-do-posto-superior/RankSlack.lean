import Mathlib.Tactic

namespace OMA.S_mo_212985.RankSlack

/-- The cross-product relation, with lower masses already reduced by their gcd. -/
theorem crossed_rank {p i U₀ S₀ Y a d : ℤ}
    (h : d * U₀ * (p * i - 2 * Y) = a * S₀ * Y) :
    d * U₀ * (p * i) = (2 * d * U₀ + a * S₀) * Y := by
  linear_combination h

theorem terminal_dvd {p i U₀ S₀ Y a d : ℤ}
    (hp : Prime p) (hy : ¬p ∣ Y)
    (h : d * U₀ * (p * i - 2 * Y) = a * S₀ * Y) :
    p ∣ 2 * d * U₀ + a * S₀ := by
  have hdiv : p ∣ (2 * d * U₀ + a * S₀) * Y := by
    rw [← crossed_rank h]
    exact ⟨d * U₀ * i, by ring⟩
  exact (hp.dvd_mul.mp hdiv).resolve_right hy

theorem lower_endpoint_form {G U U₀ S₀ B k a d h J : ℤ}
    (hU : G * U₀ = U) (hS : G * S₀ = B * k - 2 * U) (hJ : h * J = 2 * U) :
    G * (2 * d * U₀ + a * S₀) = a * B * k + (d - a) * (h * J) := by
  calc
    G * (2 * d * U₀ + a * S₀) = 2 * d * (G * U₀) + a * (G * S₀) := by ring
    _ = a * B * k + (d - a) * (h * J) := by
      rw [hU, hS, hJ]
      ring

theorem denominator_lower {a d : ℤ} (hd : 0 < d)
    (hlower : (16 : ℚ) / 17 < (a : ℚ) / d) (hupper : (a : ℚ) / d < 1) :
    18 ≤ d := by
  have hdq : (0 : ℚ) < d := by exact_mod_cast hd
  have hl : (16 : ℚ) * d < 17 * a := by
    have hl := (div_lt_div_iff₀ (by norm_num : (0 : ℚ) < 17) hdq).mp hlower
    linarith
  have hr : (a : ℚ) < d := by
    simpa using (div_lt_iff₀ hdq).mp hupper
  have hli : (16 : ℤ) * d < 17 * a := by exact_mod_cast hl
  have hri : a < d := by exact_mod_cast hr
  omega

theorem reduced_lower_mass_bound {p U₀ S₀ a d : ℤ}
    (hU : 0 < U₀) (hS : 0 < S₀) (ha : 0 < a) (had : a < d)
    (hsmall : 25 * S₀ < U₀) (hdiv : p ∣ 2 * d * U₀ + a * S₀) :
    25 * p < 51 * d * U₀ := by
  have hd : 0 < d := lt_trans ha had
  have hM : 0 < 2 * d * U₀ + a * S₀ := by positivity
  have hle : p ≤ 2 * d * U₀ + a * S₀ := Int.le_of_dvd hM hdiv
  have h1 := mul_lt_mul_of_pos_left hsmall ha
  have h2 := mul_lt_mul_of_pos_right had hU
  nlinarith only [hle, h1, h2]

#print axioms crossed_rank
#print axioms terminal_dvd
#print axioms lower_endpoint_form
#print axioms denominator_lower
#print axioms reduced_lower_mass_bound

end OMA.S_mo_212985.RankSlack
