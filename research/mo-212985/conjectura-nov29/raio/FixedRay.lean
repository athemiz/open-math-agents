import Mathlib

namespace OMA.S_mo_212985.FixedRay

open scoped BigOperators

/-- The quadratic expression for the prime sum at a lower coincidence. -/
theorem mass_on_ray {b t p g m k : ℤ}
    (mass : 8 * p = (2*b+1)^2 - (2*t+1)^2)
    (cutoff : b = m*g) (index : 2*t+1 = (2*m-k)*g) :
    8*p = k*(4*m-k)*g^2 + 4*b + 1 := by
  rw [mass, index, cutoff]
  ring

/-- Bounds for the sum of twice the signed displacements from the midpoint. -/
theorem midpoint_bounds {b h : ℤ} (s : Finset ℤ)
    (inside : ∀ q ∈ s, b < q ∧ q ≤ b+h)
    (count : (s.card : ℤ) ≤ h) (pos : 0 ≤ h) :
    -(h^2) ≤ 2 * (∑ q ∈ s, q) - (2*b+h)*(s.card : ℤ) ∧
     2 * (∑ q ∈ s, q) - (2*b+h)*(s.card : ℤ) ≤ h^2 := by
  have low := Finset.sum_le_sum (s := s) (f := fun _ : ℤ => -h)
    (g := fun q : ℤ => 2*q-(2*b+h)) (fun q hq => by have := (inside q hq).1; omega)
  have high := Finset.sum_le_sum (s := s) (f := fun q : ℤ => 2*q-(2*b+h))
    (g := fun _ : ℤ => h) (fun q hq => by have := (inside q hq).2; omega)
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.sum_sub_distrib] at low high
  simp only [Finset.mul_sum]
  have square := mul_le_mul_of_nonneg_right count pos
  constructor <;> nlinarith

/-- Within the short-gap threshold the cutoff difference is divisible by
four times the square of the reduced denominator, with a fixed prime sum. -/
theorem gap_on_ray {m c g d h n s : ℤ}
    (coprime : IsCoprime (2*m) c)
    (width : h = 2*m*d) (height : 0 < g+d)
    (short : h+h^2 < g+d) (hpos : 0 ≤ h)
    (mass : 2*s = c*d*(g+d)+h)
    (lo : -(h^2) ≤ 2*s-(2*m*g+h)*n)
    (hi : 2*s-(2*m*g+h)*n ≤ h^2) :
    (4*m^2 ∣ h) ∧ (2*m*n = c*d) ∧ 2*s-(2*m*g+h)*n = h := by
  let u := 2*m*n-c*d
  have identity : (g+d)*u = h-(2*s-(2*m*g+h)*n) := by
    dsimp [u]
    rw [mass, width]
    ring
  have zero : u = 0 := by
    by_contra different
    rcases lt_or_gt_of_ne different with negative | positive
    · have below : u ≤ -1 := by omega
      have bound := mul_le_mul_of_nonneg_left below height.le
      nlinarith
    · have above : 1 ≤ u := by omega
      have bound := mul_le_mul_of_nonneg_left above height.le
      nlinarith
  have rank : 2*m*n = c*d := sub_eq_zero.mp zero
  have divisor : 2*m ∣ c*d := ⟨n, rank.symm⟩
  obtain ⟨j, step⟩ := coprime.dvd_of_dvd_mul_left divisor
  refine ⟨⟨j, ?_⟩, rank, ?_⟩
  · rw [width, step]
    ring
  · rw [zero, mul_zero] at identity
    linarith

/-- The explicit prime-sum bound beyond the search frontier implies the
reduced numerator is below three times the denominator divided by 92. -/
theorem numerator_barrier {m k : ℤ} (range : k ≤ 2*m)
    (prime_sum_bound : 773*k*(4*m-k) < 100*m^2) : 92*k < 3*m := by
  by_contra! lower
  have x : 0 ≤ 92*k-3*m := by omega
  have y : 0 ≤ 365*m-92*k := by omega
  nlinarith [mul_nonneg x y, sq_nonneg m]

theorem first_denominators {m k : ℤ} (kpos : 0 < k) (odd : Odd k)
    (barrier : 92*k < 3*m) :
    31 ≤ m ∧ (m ≤ 92 → k = 1) := by
  obtain ⟨a, ha⟩ := odd
  omega

#print axioms mass_on_ray
#print axioms midpoint_bounds
#print axioms gap_on_ray
#print axioms numerator_barrier
#print axioms first_denominators

end OMA.S_mo_212985.FixedRay
