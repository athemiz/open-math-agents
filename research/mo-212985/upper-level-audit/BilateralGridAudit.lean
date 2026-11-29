import BilateralPrimeGrid

open OMA.S_mo_212985 OMA.S_mo_212985.Progress
open OMA.S_mo_212985.RadicalPhase OMA.S_mo_212985.BilateralPrimeGrid

example : labelDistance 4 (4 - gap 28 17) = 2 := by
  norm_num [labelDistance, gap]

example : labelDistance 2 (3 - gap 10 10) = 1 := by
  have notRat : ¬ ∃ r : ℚ, (r : ℝ) = gap 10 10 := by
    intro hyp
    obtain ⟨_, ⟨n, eq⟩⟩ := (rational_gap_iff (by decide : (0 : ℤ) ≤ 10)
      (by decide : (0 : ℤ) < 10)).mp hyp
    by_cases small : n ≤ 12
    · have bound := mul_self_le_mul_self (by positivity : (0 : ℤ) ≤ (n : ℤ))
          (show (n : ℤ) ≤ 12 by omega)
      nlinarith only [eq, bound]
    · have bound := mul_self_le_mul_self (by decide : (0 : ℤ) ≤ 13)
          (show (13 : ℤ) ≤ n by omega)
      nlinarith only [eq, bound]
  have no := mt (distance_two_iff_rational (by decide : (0 : ℤ) ≤ 10)
    (by decide : (0 : ℤ) ≤ 10) (by decide : 0 < (2 : ℕ)) 3).mp notRat
  exact (label_distance_one_or_two 2 (3-gap 10 10)).resolve_right no

#print axioms original_iff_adjacent_labels
