import AllPrimeJumps

open OMA.S_mo_212985 OMA.S_mo_212985.Progress

example (p : ℕ) (prime : p.Prime) {x y : ℤ}
    (hx : x ∈ integerSums ∩ nonprimeSums) (hy : y ∈ integerSums ∩ nonprimeSums)
    (l : primes (p : ℤ)-p < x) (h : x ≤ primes (p : ℤ))
    (l' : primes (p : ℤ)-p < y) (h' : y ≤ primes (p : ℤ)) : x = y :=
  AllPrimeJumps.official_lower_values_subsingleton p prime ⟨hx, l, h⟩ ⟨hy, l', h'⟩

#print axioms ThetaMass.theta_sq_le_mass
#print axioms FiniteChebyshev.mass_at_eight
#print axioms FiniteChebyshev.mass_at_nine
#print axioms MiddleLowerSpacing.no_second
#print axioms AllPrimeJumps.at_most_one
#print axioms AllPrimeJumps.official_lower_values_subsingleton
