import Reducao

namespace OMA.S_mo_212985.Progress

private def pellStep (u a : ℤ) : ℤ × ℤ := (15 * u + 224 * a, u + 15 * a)

theorem pell13_from_historical_pell12 :
    pellStep (2 * 131097616959254400 + 1) 17518655960144820 =
      (2 * 3928553721925035847 + 1, 524975073320681101) := by
  norm_num [pellStep]

theorem pell14_from_pell13 :
    pellStep (2 * 3928553721925035847 + 1) 524975073320681101 =
      (2 * 117725514040791821024 + 1, 15731733543660288210) := by
  norm_num [pellStep]

theorem pell13_target_identities :
    (3928553721925035847 : ℤ) * (3928553721925035847 + 1) =
      2 * 7716767173025525941682359207080021628 ∧
    (28 : ℤ) * 524975073320681101 ^ 2 = 7716767173025525941682359207080021628 := by
  norm_num

theorem pell14_target_identities :
    (117725514040791821024 : ℤ) * (117725514040791821024 + 1) =
      2 * 6929648328084336097937255424247420114800 ∧
    (28 : ℤ) * 15731733543660288210 ^ 2 = 6929648328084336097937255424247420114800 := by
  norm_num

/-- The weighted prime sum at the cutoff is the external computational input. -/
theorem pell13_target_excluded
    (prime_sum : primes 3975806887682051691 = 186753031044495252469780899192424258) :
    (7716767173025525941682359207080021628 : ℤ) ∉ integerSums ∩ nonprimeSums ∩ primeSums := by
  refine nonprime_bracket 3975806887682051690 _ _ ?_ prime_sum ?_ ?_
  · intro hp
    have factor : 3 ∣ (3975806887682051690 + 1 : ℕ) := ⟨1325268962560683897, by decide⟩
    rcases (Nat.dvd_prime hp).mp factor with h | h <;> omega
  · norm_num
  · norm_num

#print axioms pell13_target_excluded

end OMA.S_mo_212985.Progress
