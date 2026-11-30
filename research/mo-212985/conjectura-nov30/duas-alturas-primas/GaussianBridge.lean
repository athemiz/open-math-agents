import Mathlib.Tactic

namespace MO212985.GaussianBridge

private theorem norm_one {k l : ℤ} (small : k^2 + l^2 < 5)
    (odd : (k^2 + l^2) % 2 = 1) : k^2 + l^2 = 1 := by
  have bounds (a : ℤ) (ha : a^2 < 5) : -2 ≤ a ∧ a ≤ 2 := by
    have sq_lt_nine : a^2 < (3 : ℤ)^2 := by norm_num; omega
    have abs_lt_three : |a| < (3 : ℤ) := by simpa using sq_lt_sq.mp sq_lt_nine
    obtain ⟨lower, upper⟩ := abs_lt.mp abs_lt_three
    omega
  obtain ⟨kmin, kmax⟩ := bounds k (by nlinarith only [small, sq_nonneg l])
  obtain ⟨lmin, lmax⟩ := bounds l (by nlinarith only [small, sq_nonneg k])
  interval_cases k <;> interval_cases l <;> norm_num at *

/-- The norm comparison and Lagrange's identity give the sharp strict bound
`5*X < 4*(p^2 + R*(p-R))` for this integer square criterion. -/
theorem square_of_norm_bridge {p R X a b c d : ℤ}
    (hp : 0 < p) (p_odd : p % 2 = 1) (hR : 0 ≤ R) (hRp : R ≤ p)
    (small : 5*X < 4*(p^2 + R*(p-R)))
    (norm_z : a^2 + b^2 = R^2 + X) (norm_w : c^2 + d^2 = (p-R)^2 + X)
    (cong_c : p ∣ c-a) (cong_d : p ∣ d-b) : ∃ n : ℤ, X = n^2 := by
  obtain ⟨k, eq_k⟩ := cong_c
  obtain ⟨l, eq_l⟩ := cong_d
  have hc : c = a + p*k := by omega
  have hd : d = b + p*l := by omega
  let n := k^2+l^2
  have comparison : p * (2*(a*k+b*l) + p*n) = p * (p-2*R) := by
    calc
      _ = (c^2+d^2) - (a^2+b^2) := by rw [hc, hd]; dsimp [n]; ring
      _ = _ := by rw [norm_z, norm_w]; ring
  have difference := mul_left_cancel₀ (ne_of_gt hp) comparison
  have lagrange : (a*l-b*k)^2 + (a*k+b*l)^2 = (R^2+X)*n := by
    rw [← norm_z]
    dsimp [n]
    ring
  have expanded : 4*n*X = 4*(a*l-b*k)^2 + (n-1)*(p^2*(n-1)+4*R*(p-R)) := by
    have dot : 2*(a*k+b*l) = p-2*R-p*n := by omega
    have dot_sq : (2*(a*k+b*l))^2 = (p-2*R-p*n)^2 := by rw [dot]
    linear_combination -4 * lagrange + dot_sq
  have short : n < 5 := by
    by_contra! large
    have bracket : 0 ≤ (5*n-1)*p^2 + 4*R*(p-R) := add_nonneg
      (mul_nonneg (by omega) (sq_nonneg p)) (mul_nonneg (mul_nonneg (by decide) hR) (by omega))
    have lower := mul_nonneg (show 0 ≤ n-5 by omega) bracket
    have bound : (4*n)*(4*(p^2+R*(p-R))) ≤ (4*n)*(5*X) := by
      nlinarith only [lower, expanded, sq_nonneg (a*l-b*k)]
    exact (not_le_of_gt small) (le_of_mul_le_mul_left bound (by omega))
  have product_odd : (p*n) % 2 = 1 := by omega
  have difference_odd : n % 2 = 1 := by
    rw [Int.mul_emod, p_odd] at product_odd
    omega
  have unit : n = 1 := norm_one short difference_odd
  rw [unit] at expanded
  exact ⟨a*l-b*k, by nlinarith only [expanded]⟩

/-- The symmetric short bound follows from the stronger sharp bound. -/
theorem square_of_short_norm_bridge {p R X a b c d : ℤ}
    (hp : 0 < p) (p_odd : p % 2 = 1) (hR : 0 ≤ R) (hRp : R ≤ p)
    (_hX : 0 < X) (small : X < 4 * (min R (p-R))^2)
    (norm_z : a^2 + b^2 = R^2 + X) (norm_w : c^2 + d^2 = (p-R)^2 + X)
    (cong_c : p ∣ c-a) (cong_d : p ∣ d-b) : ∃ n : ℤ, X = n^2 := by
  have hS : 0 ≤ p-R := by omega
  have hmin := le_min hR hS
  have minimum : (min R (p-R))^2 ≤ R*(p-R) := by
    rw [pow_two]
    exact mul_le_mul (min_le_left _ _) (min_le_right _ _) hmin hR
  have window : 5*X < 4*(p^2+R*(p-R)) := by
    nlinarith only [small, minimum, sq_nonneg (p-2*R)]
  exact square_of_norm_bridge hp p_odd hR hRp window norm_z norm_w cong_c cong_d

/-- The strict bound cannot be replaced by its weak form, even at `p = 7`. -/
theorem equality_can_fail : ∃ p R X a b c d : ℤ,
    0 < p ∧ p % 2 = 1 ∧ 0 < R ∧ R < p ∧ 0 < X ∧ 5*X = 4*(p^2 + R*(p-R)) ∧
    a^2 + b^2 = R^2 + X ∧ c^2 + d^2 = (p-R)^2 + X ∧ p ∣ c-a ∧ p ∣ d-b ∧
    ¬ (∃ n : ℤ, X = n^2) := by
  refine ⟨7, 1, 44, -3, -6, 4, 8, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, ?_⟩
  rintro ⟨n, hn⟩
  have lower : (6 : ℤ)^2 < n^2 := by rw [← hn]; decide
  have upper : n^2 < (7 : ℤ)^2 := by rw [← hn]; decide
  have lo := sq_lt_sq.mp lower
  have hi := sq_lt_sq.mp upper
  norm_num at lo hi
  omega

#print axioms square_of_norm_bridge
#print axioms square_of_short_norm_bridge
#print axioms equality_can_fail

end MO212985.GaussianBridge
