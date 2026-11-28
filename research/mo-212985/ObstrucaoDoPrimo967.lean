import Mathlib

namespace OMA.S_mo_212985.Prime967

/-- The modulus-32 relation for a signed odd numerator and its odd denominator. -/
theorem numerator_congruence (d k : ℤ) (hd : Odd d) :
    32 ∣ (d+4*k)^2 + 2*d*(d+4*k) - 3*d^2 := by
  obtain ⟨j, rfl⟩ := hd
  have parity : (∃ m : ℤ, k = 2*m) ∨ (∃ m : ℤ, k = 2*m+1) := by
    by_cases h : k % 2 = 0
    · exact Or.inl ⟨k/2, by omega⟩
    · exact Or.inr ⟨k/2, by omega⟩
  rcases parity with ⟨m,rfl⟩ | ⟨m,rfl⟩
  · exact ⟨m*(2*m+(2*j+1)), by ring⟩
  · exact ⟨(2*m+1)*(m+j+1), by ring⟩

private def factor (useFactor : Bool) (p : Nat) : Nat := if useFactor then p else 1

private def squareMod23 (n : Nat) : Bool :=
  (List.range 23).any (fun r => (r*r)%23 == n%23)

/-- The three incident positive squarefree parts cannot have the required
residues both at 2 and at 23.  The bits select prime divisors of the three gaps. -/
theorem incompatible (a b c d e f g : Bool) :
    let u := factor a 11 * factor b 967
    let v := factor c 5 * factor d 19841
    let w := factor e 7 * factor f 79 * factor g 691
    ((u%8 == v%8) && ((u+w)%8 == 0) && squareMod23 (u*w)) = false := by
  decide +revert

theorem gap_factorizations :
    (3744224 : ℕ) / 4 = 2^3 * 11^2 * 967 ∧
    (3744224 - 569664 : ℕ) / 4 = 2^3 * 5 * 19841 ∧
    (3744224 - 687240 : ℕ) / 4 = 2 * 7 * 79 * 691 ∧
    936056 % 23 = 2 ∧ 764246 % 23 = 2 ∧ 5^2 % 23 = 2 := by decide

end OMA.S_mo_212985.Prime967
