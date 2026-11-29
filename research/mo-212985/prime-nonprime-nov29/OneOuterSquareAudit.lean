import OneOuterSquare

open OMA.S_mo_212985.Progress
open OMA.S_mo_212985.OneOuterSquare

#print axioms progression_parameters
#print axioms normalized_progression_prime_factors
#print axioms overlap_nonsquare_normalized

example : ¬ ∃ a : ℤ, a ^ 2 = 41 := by
  have result := overlap_nonsquare_normalized (p := 3) (B := 4)
    (by decide) (by decide) (by decide +kernel)
    (Or.inl ⟨1, by decide +kernel, by decide +kernel⟩)
  have h : primes (3 : ℤ) = 5 := by decide +kernel
  norm_num [h] at result
  rintro ⟨a, ha⟩
  exact result a ha
