import DirectionOfTwentyEight

open OMA.S_mo_212985.Progress OMA.S_mo_212985.DirectionOfTwentyEight

example (t B : ℕ) :
    (others (B : ℤ) = total (t : ℤ) ∧
      19 * (2 * (t : ℤ) + 1) = 15 * (2 * (B : ℤ) + 1)) ↔ t = 7 ∧ B = 9 :=
  lower_direction_iff

example (t B : ℤ) (nonnegative : 0 ≤ B) (hit : others B = total t)
    (direction : 19 * (2 * t + 1) = 15 * (2 * B + 1)) : t = 7 ∧ B = 9 :=
  unique_lower_direction_int nonnegative hit direction

example (t p : ℕ) :
    (primes (p : ℤ) = total (t : ℤ) ∧
      23 * (2 * (t : ℤ) + 1) = 15 * (2 * (p : ℤ) + 1)) ↔ t = 7 ∧ p = 11 :=
  upper_direction_iff

example (t p : ℤ) (nonnegative : 0 ≤ p) (hit : primes p = total t)
    (direction : 23 * (2 * t + 1) = 15 * (2 * p + 1)) : t = 7 ∧ p = 11 :=
  unique_upper_direction_int nonnegative hit direction

#print axioms prime_sum_bound
#print axioms unique_lower_direction
#print axioms lower_direction_iff
#print axioms unique_lower_direction_int
#print axioms unique_upper_direction
#print axioms upper_direction_iff
#print axioms unique_upper_direction_int
