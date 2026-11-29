import CorteDoFatorMaior

namespace OMA.S_mo_212985.PrimeCrossing

open Progress

private theorem gap_dvd {M x y : ℤ} (cop : M.gcd 8=1)
    (dx : M ∣ 8*x+1) (dy : M ∣ 8*y+1) : M ∣ x-y := by
  have prod : M ∣ 8*(x-y) := by
    rw [show 8*(x-y)=(8*x+1)-(8*y+1) by ring]
    exact dvd_sub dx dy
  exact Int.dvd_of_dvd_mul_right_of_gcd_one prod cop

/-- A divisor of the target discriminant exceeding the width of the actual
prime-prefix crossing decides equality, and excludes the preceding sum. -/
theorem exact_upper_test {n : ℕ} {Y M : ℤ} (cop : M.gcd 8=1)
    (target : M ∣ 8*Y+1) (wide : (n : ℤ)+1<M)
    (left : primes (n : ℤ)<Y) (right : Y≤primes ((n+1 : ℕ) : ℤ)) :
    (primes ((n+1 : ℕ) : ℤ)=Y ↔ M ∣ 8*primes ((n+1 : ℕ) : ℤ)+1) ∧
    ¬ (M ∣ 8*primes (n : ℤ)+1) := by
  have step := (LargeFactorCut.prime_increment_bounds n).2
  constructor
  · constructor
    · rintro e; rwa [e]
    · intro hit
      by_contra neq
      have pos : 0<primes ((n+1 : ℕ) : ℤ)-Y := by omega
      have bound := Int.le_of_dvd pos (gap_dvd cop hit target)
      omega
  · intro bad
    have pos : 0<Y-primes (n : ℤ) := by omega
    have bound := Int.le_of_dvd pos (gap_dvd cop target bad)
    omega

#print axioms exact_upper_test

end OMA.S_mo_212985.PrimeCrossing
