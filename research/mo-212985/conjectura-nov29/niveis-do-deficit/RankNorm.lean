import Mathlib.Tactic

namespace MO212985.RankNorm

theorem discriminant_obstruction {p b δ : ℕ} (coprime : p.Coprime b)
    (positive : 0 < δ) (short : δ < p ^ 2) :
    ¬p ^ 2 ∣ b ^ 2 * δ := by
  intro h
  have hc : (p ^ 2).Coprime (b ^ 2) := Nat.Coprime.pow 2 2 coprime
  exact (not_le_of_gt short) (Nat.le_of_dvd positive (hc.dvd_of_dvd_mul_left h))

def disc (b k j c : ℤ) : ℤ := (2*b-1)^2 - 8*(b*(k+j)-c)
def coefficient (b k j c y : ℤ) : ℤ := 2*c+b*(2*b-1-2*k-2*j)-2*y
def norm (b k j c y : ℤ) : ℤ :=
  let m := b*(k+j)+y-c
  m^2+b*m-2*b^2*y

theorem lower_discriminant (b k j c y : ℤ) :
    coefficient b k j c y ^ 2 - b ^ 2 * disc b k j c = 4 * norm b k j c y := by
  unfold coefficient disc norm
  ring

theorem upper_discriminant (b k j c y : ℤ) :
    (2*(b*(k+j)+y-c)+b)^2 - b^2*(8*y+1) = 4 * norm b k j c y := by
  unfold norm
  ring

/-- At an actual lower coincidence the norm distinguishes the two formal roots. -/
theorem lower_coincidence (b t k j y c : ℤ)
    (rank : k+j=t) (mass : 2*c=t*(t+1)) :
    norm b k j c y = (y-c)*((y-c)-b*(2*b-1-2*t)) := by
  unfold norm
  rw [rank]
  linear_combination -b^2 * mass

#print axioms discriminant_obstruction
#print axioms lower_discriminant
#print axioms upper_discriminant
#print axioms lower_coincidence

end MO212985.RankNorm
