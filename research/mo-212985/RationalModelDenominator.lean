import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Rat.Lemmas

namespace OMA.S_mo_212985.DiscriminantSupport

/-- The invariant given by a cubed numerator and a discriminant. -/
def jFraction (c delta : ℤ) : ℚ :=
  Rat.divInt (c ^ 3) delta

/-- The denominator in lowest terms divides the absolute discriminant. -/
theorem j_den_divides (c delta : ℤ) : (jFraction c delta).den ∣ delta.natAbs :=
  Int.natCast_dvd.mp (Rat.den_dvd (c ^ 3) delta)

theorem j_den_eq {c delta : ℤ} (nonzero : delta ≠ 0) :
    (jFraction c delta).den = delta.natAbs / delta.gcd (c ^ 3) := by
  simp only [jFraction, Rat.den_divInt, if_neg nonzero]

/-- A prime divisor of the discriminant survives normalization when it
does not divide the original numerator base. -/
theorem terminal_dvd_j_den {p : ℕ} {c delta : ℤ}
    (hp : p.Prime) (nonzero : delta ≠ 0)
    (dividesDelta : (p : ℤ) ∣ delta) (avoidsC : ¬ (p : ℤ) ∣ c) :
    p ∣ (jFraction c delta).den := by
  have primeInt : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  obtain ⟨factor, numeratorEq, denominatorEq⟩ :=
    Rat.num_den_mk (q := jFraction c delta) (n := c ^ 3) nonzero rfl
  have avoidsFactor : ¬ (p : ℤ) ∣ factor := by
    intro dividesFactor
    apply avoidsC
    apply primeInt.dvd_of_dvd_pow (n := 3)
    rw [numeratorEq]
    exact dvd_mul_of_dvd_left dividesFactor _
  rw [denominatorEq] at dividesDelta
  exact Int.natCast_dvd_natCast.mp ((primeInt.dvd_mul.mp dividesDelta).resolve_left avoidsFactor)

#print axioms j_den_divides
#print axioms j_den_eq
#print axioms terminal_dvd_j_den

end OMA.S_mo_212985.DiscriminantSupport
