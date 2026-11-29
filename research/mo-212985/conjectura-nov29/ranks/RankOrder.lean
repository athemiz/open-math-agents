import Mathlib

namespace OMA.S_mo_212985.RankOrder

/-- When the next prime satisfies the mean inequality with this margin,
the centered square divided by the squared prime rank increases. -/
theorem upper_step {i p s : ℤ} (ipos : 0 < i) (ppos : 2 ≤ p)
    (mandl : 2*s ≤ (i-1)*p) :
    (8*s+1)*(i+1)^2 < (8*(s+p)+1)*i^2 := by
  have hi : 0 ≤ i*p-2*s-p := by nlinarith
  have prod := mul_nonneg (show 0 ≤ 8*i+4 by omega) hi
  have ip : 0 ≤ (4*p-2)*(i-1) := mul_nonneg (by omega) (by omega)
  nlinarith

/-- A bound on the next nonprime relative to the earlier mean makes
the centered square divided by squared nonprime rank decrease. -/
theorem lower_step {j b c : ℤ} (jpos : 0 < j) (cpos : 0 ≤ c)
    (mean_bound : j*b ≤ 2*c) :
    (8*(c+b)+1)*j^2 < (8*c+1)*(j+1)^2 := by
  have surplus := mul_nonneg (show 0 ≤ 8*j by omega)
    (show 0 ≤ 2*c-j*b by omega)
  nlinarith

/-- At two genuine common masses, growth of the normalized upper values
and decline of the lower ones force the ratio of the two ranks to grow. -/
theorem rank_ratio {u₁ u₂ v₁ v₂ i₁ i₂ j₁ j₂ : ℝ}
    (hi₁ : 0 < i₁) (hi₂ : 0 < i₂) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hu₁ : 0 < u₁)
    (first : i₁*u₁ = j₁*v₁) (second : i₂*u₂ = j₂*v₂)
    (upper : u₁ < u₂) (lower : v₂ < v₁) :
    j₁/i₁ < j₂/i₂ := by
  have first_eq : j₁/i₁ = u₁/v₁ := (div_eq_div_iff hi₁.ne' hv₁.ne').2 (by linarith)
  have second_eq : j₂/i₂ = u₂/v₂ := (div_eq_div_iff hi₂.ne' hv₂.ne').2 (by linarith)
  rw [first_eq, second_eq]
  apply (div_lt_div_iff₀ hv₁ hv₂).2
  exact (mul_lt_mul_of_pos_left lower hu₁).trans (mul_lt_mul_of_pos_right upper hv₁)

#print axioms upper_step
#print axioms lower_step
#print axioms rank_ratio

end OMA.S_mo_212985.RankOrder
