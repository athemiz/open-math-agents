import ParidadeDaFaixaPell

namespace OMA.S_mo_212985.PellStrip

/-- For a lower triangular prefix, the actual difference S between
the nonprime and prime prefixes satisfies 2S=2t(t+1)-B(B+1).
If 8(B-t)²+1 is square, its factorization excludes primes above B+t+1. -/
theorem square_excludes_terminal {p : ℕ} {B t h x S : ℤ}
    (prime : p.Prime) (gap : B=t+h) (positive : 0<h) (half : h≤t)
    (xpos : 0≤x) (pell : x*x=8*h*h+1)
    (sumpos : 0<S) (diff : 2*S=2*t*(t+1)-B*(B+1))
    (upper : B+t+1<(p:ℤ)) : ¬(p:ℤ) ∣ S := by
  let A := B+t+1-3*h
  have aPositive : 0<A := by dsimp [A]; omega
  have cap : x≤3*h := by
    by_contra! bad
    have bound := mul_self_le_mul_self (show 0≤3*h+1 by omega) (show 3*h+1≤x by omega)
    nlinarith [sq_nonneg h]
  have product : (A-x)*(A+x)=8*S := by
    dsimp [A]
    rw [gap] at diff ⊢
    nlinarith only [diff,pell]
  have high : A+x<(p:ℤ) := by dsimp [A]; omega
  have leftPos : 0<A-x := by
    by_contra! nonpos
    have := mul_nonpos_of_nonpos_of_nonneg nonpos (show 0≤A+x by omega)
    omega
  intro divides
  have both : (p:ℤ) ∣ (A-x)*(A+x) := by
    rw [product]
    exact dvd_mul_of_dvd_right divides 8
  rcases (Nat.prime_iff_prime_int.mp prime).dvd_mul.mp both with d | d
  · have := Int.le_of_dvd leftPos d
    omega
  · have := Int.le_of_dvd (show 0<A+x by omega) d
    omega

#print axioms square_excludes_terminal

end OMA.S_mo_212985.PellStrip
