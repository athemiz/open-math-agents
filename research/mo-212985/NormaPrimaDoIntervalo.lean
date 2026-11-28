import CotaPonderadaDosPrimos

namespace OMA.S_mo_212985.PrimeIntervalNorm

open Progress

/-- Two small, positive coordinates representing the same positive norm
    force that norm to be composite. -/
theorem two_small_representations {N u z A v : ℤ}
    (pos : 0 < N) (hu : 0 ≤ u) (ha : 0 ≤ A) (hv : 0 ≤ v) (lt : v < z)
    (nu : u ^ 2 = N + 2*z^2) (na : A^2 = N + 2*v^2)
    (small : 4*z^2 < N) : ¬ Prime N := by
  have hz : 0 ≤ z := by omega
  have v2 : v^2 ≤ z^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr lt.le) (add_nonneg hz hv)]
  have au : A ≤ u := by
    by_contra! h
    have := mul_pos (sub_pos.mpr h) (show 0 < A+u by omega)
    nlinarith only [this, nu, na, v2]
  have diff : (u*A)^2 - (N+2*z*v)^2 = 2*N*(z-v)^2 := by
    rw [mul_pow, nu, na]
    ring
  have positive : 0 < 2*N*(z-v)^2 := by positivity
  have low : N+2*z*v < u*A := by
    by_contra! h
    have bound := mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ N+2*z*v+u*A by positivity)
    nlinarith only [bound, diff, positive]
  have high : u*A+2*z*v-N < N := by
    have h₁ := mul_le_mul_of_nonneg_left au hu
    have h₂ := mul_le_mul_of_nonneg_left lt.le hz
    nlinarith only [h₁, h₂, nu, small]
  have prod : (u*A+2*z*v-N)*(u*A-2*z*v-N) = N*(u-A)^2 := by
    have key : (u^2-N)*(A^2-N) = 4*z^2*v^2 := by rw [nu, na]; ring
    nlinarith only [key]
  intro prime
  rcases prime.dvd_mul.mp (show N ∣ (u*A+2*z*v-N)*(u*A-2*z*v-N) from ⟨_,prod⟩) with h | h
  · have := Int.le_of_dvd (show 0 < u*A+2*z*v-N by nlinarith only [low, mul_nonneg hz hv]) h
    omega
  · have := Int.le_of_dvd (show 0 < u*A-2*z*v-N by linarith only [low]) h
    nlinarith only [this, high, mul_nonneg hz hv]

/-- Use the real lower prime and nonprime prefixes. The two simple size
    assumptions on B-t hold above the continuous search frontier. -/
theorem quartic_interval_sum_not_prime {t B r : ℕ}
    (anchor : others (B : ℤ) = total (t : ℤ))
    (quartic : total (t : ℤ) - primes (B : ℤ) = 2*(r : ℤ)^4)
    (spos : t < B) (smallGap : 8*((B : ℤ)-t) ≤ B)
    (largeGap : (B : ℤ) < ((B : ℤ)-t)^2) :
    ¬ Prime ((2*(r : ℤ))^4+1) := by
  let s : ℤ := (B : ℤ)-t
  let z : ℤ := 2*s
  let u : ℤ := 2*(B : ℤ)-4*s+1
  let v : ℤ := 2*(r : ℤ)
  let N : ℤ := v^4+1
  have sp : 0 < s := by dsimp [s]; omega
  have sg : 8*s ≤ (B : ℤ) := smallGap
  have lg : (B : ℤ) < s^2 := largeGap
  have un : 0 ≤ u := by dsimp [u]; omega
  have vn : 0 ≤ v := by dsimp [v]; positivity
  have nn : 0 < N := by dsimp [N]; positivity
  have nu : u^2 = N+2*z^2 := by
    dsimp [u,N,z,s,v]
    nlinarith only [anchor, quartic, twice_total B, twice_total t, partition (B : ℤ)]
  have na : (v^2+1)^2 = N+2*v^2 := by dsimp [N]; ring
  have v2 : v^2 < u := by
    by_contra! h
    have q := mul_nonneg (sub_nonneg.mpr h) (add_nonneg (sq_nonneg v) un)
    dsimp [N] at nu
    nlinarith only [q,nu,sq_nonneg z]
  have vz : v < z := by
    by_contra! h
    have q := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ v+z by dsimp [z]; omega)
    dsimp [u,z] at v2 q
    nlinarith only [q, v2, sp, lg, sg]
  have scale : 3*z < u := by dsimp [u,z]; omega
  have zn : 0 ≤ z := by dsimp [z]; omega
  have q := mul_pos (sub_pos.mpr scale) (show 0 < u+3*z by omega)
  exact two_small_representations nn un (by positivity) vn vz nu na
    (by nlinarith only [q,nu,sq_nonneg z])

#print axioms two_small_representations
#print axioms quartic_interval_sum_not_prime

end OMA.S_mo_212985.PrimeIntervalNorm
