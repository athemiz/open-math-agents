import ContinuousSixth

open OMA.S_mo_212985 OMA.S_mo_212985.LowerFactors.Range.SixthBoundary

example {x : ℤ} (hit : x ∈ integerSums ∩ nonprimeSums ∩ primeSums)
    (bound : x ≤ 208973311797279654) : x = 28 := by
  have hx : x ∈ (integerSums ∩ nonprimeSums ∩ primeSums) ∩ Set.Iic (208973311797279654 : ℤ) :=
    ⟨hit, bound⟩
  rwa [singleton_through_sixth_prime_window, Set.mem_singleton_iff] at hx

#print axioms singleton_through_sixth_prime_window
