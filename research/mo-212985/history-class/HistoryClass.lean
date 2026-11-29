import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OMA.S_mo_212985.HistoryClass

/-- A square product provides an integer equal to the real squared half-difference. -/
theorem exists_square_increment {A E : ℕ} (oddA : Odd A) (hE : 0 < E)
    (squareA : IsSquare (A * (A + 8 * E))) :
    ∃ z : ℕ, z * z = A * (A + 8 * E) ∧ ∃ m : ℤ,
      0 < m ∧ m < 2 * (E : ℤ) ∧
      2 * m = (A : ℤ) + 4 * (E : ℤ) - (z : ℤ) ∧
      m * ((A : ℤ) + 4 * (E : ℤ) - m) = 4 * (E : ℤ)^2 := by
  obtain ⟨z, square⟩ := squareA
  have oddShift : Odd (A + 8 * E) := by
    rw [Nat.odd_iff] at oddA ⊢
    omega
  have oddZ : Odd z := by
    have both : Odd (z * z) := square ▸ oddA.mul oddShift
    exact (Nat.odd_mul.mp both).1
  obtain ⟨Ahalf, hAhalf⟩ := oddA
  obtain ⟨zhalf, hzhalf⟩ := oddZ
  have Apos : 0 < (A : ℤ) := by omega
  have Epos : 0 < (E : ℤ) := by omega
  have squareZ : (z : ℤ)^2 = (A : ℤ) * ((A : ℤ) + 8 * (E : ℤ)) := by
    exact_mod_cast (show z^2 = A * (A + 8 * E) by rw [pow_two, ← square])
  have left : (A : ℤ) < (z : ℤ) := by
    by_contra! order
    have release := mul_nonneg (sub_nonneg.mpr order) (show 0 ≤ (A : ℤ) + z by omega)
    nlinarith only [release, squareZ, mul_pos Apos Epos]
  have right : (z : ℤ) < (A : ℤ) + 4 * (E : ℤ) := by
    by_contra! order
    have release := mul_nonneg (sub_nonneg.mpr order)
      (show 0 ≤ (z : ℤ) + ((A : ℤ) + 4 * (E : ℤ)) by omega)
    nlinarith only [release, squareZ, pow_pos Epos 2]
  let m : ℤ := (Ahalf : ℤ) + 2 * (E : ℤ) - (zhalf : ℤ)
  have half : 2 * m = (A : ℤ) + 4 * (E : ℤ) - z := by
    dsimp [m]
    omega
  have squareHalf : ((A : ℤ) + 4 * (E : ℤ) - 2 * m)^2 = (z : ℤ)^2 := by
    rw [show (A : ℤ) + 4 * (E : ℤ) - 2 * m = z by omega]
  exact ⟨z, square.symm, m, by omega, by omega, half, by nlinarith only [squareHalf, squareZ]⟩

/-- The exact factorisations bound the decrease between two integral increments. -/
theorem increment_gap_bound {a c e m n : ℤ} (ha : 0 < a) (hc : a < c) (he : 0 < e)
    (hm0 : 0 < m) (hn0 : 0 < n) (hm2 : m < 2 * e) (hn2 : n < 2 * e)
    (hm : m * (a + 4 * e - m) = 4 * e^2) (hn : n * (c + 4 * e - n) = 4 * e^2) :
    n < m ∧ a^2 * (m - n) < 4 * e^2 * (c - a) := by
  have mnPos := mul_pos hm0 hn0
  have twoE : 0 < 2 * e := by omega
  have mnSmall : m * n < 4 * e^2 := calc
    m * n < (2 * e) * n := mul_lt_mul_of_pos_right hm2 hn0
    _ < (2 * e) * (2 * e) := mul_lt_mul_of_pos_left hn2 twoE
    _ = 4 * e^2 := by ring
  have area : (c - a) * (m * n) = (m - n) * (4 * e^2 - m * n) := calc
    (c - a) * (m * n) = m * (n * (c + 4 * e - n)) - n * (m * (a + 4 * e - m)) +
        (n - m) * (m * n) := by ring
    _ = (m - n) * (4 * e^2 - m * n) := by rw [hn, hm]; ring
  have delta : 0 < m - n := by
    have prod : 0 < (c - a) * (m * n) := mul_pos (sub_pos.mpr hc) mnPos
    rw [area] at prod
    exact pos_of_mul_pos_left prod (sub_nonneg.mpr mnSmall.le)
  have normProduct : ((a + 4 * e - m) * (c + 4 * e - n)) * (m * n) = (4 * e^2)^2 := by
    calc
      _ = (m * (a + 4 * e - m)) * (n * (c + 4 * e - n)) := by ring
      _ = (4 * e^2)^2 := by simp only [hm, hn, pow_two]
  have fA : a + 2 * e ≤ a + 4 * e - m := by omega
  have fC : a + 2 * e ≤ c + 4 * e - n := by omega
  have fProduct : a^2 + 4 * e^2 < (a + 4 * e - m) * (c + 4 * e - n) := calc
    a^2 + 4 * e^2 < (a + 2 * e) * (a + 2 * e) := by nlinarith only [mul_pos ha he]
    _ ≤ _ := mul_le_mul fA fC (by omega) (by omega)
  have projected : a^2 * (m * n) < (4 * e^2) * (4 * e^2 - m * n) := by
    have signed := mul_lt_mul_of_pos_right fProduct mnPos
    rw [normProduct] at signed
    nlinarith only [signed]
  have scaled : (a^2 * (m - n)) * (m * n) < (4 * e^2 * (c - a)) * (m * n) := calc
    (a^2 * (m - n)) * (m * n) = (a^2 * (m * n)) * (m - n) := by ring
    _ < ((4 * e^2) * (4 * e^2 - m * n)) * (m - n) := mul_lt_mul_of_pos_right projected delta
    _ = (4 * e^2) * ((m - n) * (4 * e^2 - m * n)) := by ring
    _ = (4 * e^2 * (c - a)) * (m * n) := by rw [← area]; ring
  exact ⟨sub_pos.mp delta, lt_of_mul_lt_mul_right scaled mnPos.le⟩

/-- Two square products give strictly ordered positive integral increments. -/
theorem two_square_products_bound {A E r : ℕ} (oddA : Odd A) (hE : 0 < E) (hr : 0 < r)
    (squareA : IsSquare (A * (A + 8 * E)))
    (squareC : IsSquare ((A + 8 * r) * (A + 8 * r + 8 * E))) :
    ∃ m n : ℤ, 0 < n ∧ n < m ∧
      m * ((A : ℤ) + 4 * (E : ℤ) - m) = 4 * (E : ℤ)^2 ∧
      n * ((A : ℤ) + 8 * (r : ℤ) + 4 * (E : ℤ) - n) = 4 * (E : ℤ)^2 ∧
      (A : ℤ)^2 * (m - n) < 32 * (E : ℤ)^2 * (r : ℤ) := by
  have oddC : Odd (A + 8 * r) := by
    rw [Nat.odd_iff] at oddA ⊢
    omega
  obtain ⟨_, _, m, hm0, hm2, _, hm⟩ := exists_square_increment oddA hE squareA
  obtain ⟨_, _, n, hn0, hn2, _, hnNat⟩ := exists_square_increment oddC hE squareC
  have hn : n * ((A : ℤ) + 8 * (r : ℤ) + 4 * (E : ℤ) - n) = 4 * (E : ℤ)^2 := by
    push_cast at hnNat
    exact hnNat
  have ha : 0 < (A : ℤ) := by
    rw [Nat.odd_iff] at oddA
    omega
  obtain ⟨ord, bound⟩ := increment_gap_bound (c := (A : ℤ) + 8 * (r : ℤ)) ha
    (by omega) (by omega) hm0 hn0 hm2 hn2 hm hn
  have scale : 4 * (E : ℤ)^2 * ((A : ℤ) + 8 * (r : ℤ) - A) = 32 * (E : ℤ)^2 * (r : ℤ) := by ring
  exact ⟨m, n, hn0, ord, hm, hn, bound.trans_eq scale⟩

/-- An explicit obstruction to simultaneous equality of the two square classes. -/
theorem square_products_obstruction {A E r : ℕ} (oddA : Odd A) (hE : 0 < E) (hr : 0 < r)
    (bound : 32 * E^2 * r ≤ A^2) :
    ¬ (IsSquare (A * (A + 8 * E)) ∧ IsSquare ((A + 8 * r) * (A + 8 * r + 8 * E))) := by
  rintro ⟨squareA, squareC⟩
  obtain ⟨m, n, _, order, _, _, strict⟩ := two_square_products_bound oddA hE hr squareA squareC
  have lower : (A : ℤ)^2 ≤ (A : ℤ)^2 * (m - n) := calc
    (A : ℤ)^2 = (A : ℤ)^2 * 1 := (mul_one _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ m - n by omega) (sq_nonneg _)
  have boundZ : 32 * (E : ℤ)^2 * (r : ℤ) ≤ (A : ℤ)^2 := by exact_mod_cast bound
  exact (not_lt_of_ge (boundZ.trans lower)) strict

#print axioms exists_square_increment
#print axioms increment_gap_bound
#print axioms two_square_products_bound
#print axioms square_products_obstruction

end OMA.S_mo_212985.HistoryClass
