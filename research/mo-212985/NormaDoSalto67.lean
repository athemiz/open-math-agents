import BaseDaProva
import Mathlib.Data.Nat.Sqrt

namespace OMA.S_mo_212985.JumpNorm67

open Progress

private def floorTable (y : Fin 16) : ℕ :=
  [23, 67, 128, 191, 254, 317, 380, 443, 507, 570, 633, 696, 760, 823, 886, 950].getD y 0

private theorem small_check :
    ∀ y : Fin 16, floorTable y ^ 2 < 4009 * (y : ℕ) ^ 2 + 536 ∧
      4009 * (y : ℕ) ^ 2 + 536 < (floorTable y + 1) ^ 2 := by
  decide +kernel

private theorem no_nonnegative_solution (y : ℕ) (x : ℤ) (hx : 0 ≤ x) :
    x ^ 2 - 4009 * (y : ℤ) ^ 2 ≠ 536 := by
  induction y using Nat.strong_induction_on generalizing x with
  | h y ih =>
    intro norm_eq
    by_cases small : y < 16
    · have square_int : (x.natAbs : ℤ) ^ 2 = 4009 * (y : ℤ) ^ 2 + 536 := by
        rw [Int.natCast_natAbs, sq_abs]
        linarith only [norm_eq]
      have square : x.natAbs ^ 2 = 4009 * y ^ 2 + 536 := by exact_mod_cast square_int
      have check := small_check ⟨y, small⟩
      have root := Nat.eq_sqrt'.mpr ⟨check.1.le, check.2⟩
      change floorTable ⟨y, small⟩ = (4009 * y ^ 2 + 536).sqrt at root
      rw [← square, Nat.sqrt_eq'] at root
      have impossible := check.1
      rw [root] at impossible
      exact (not_lt_of_ge square.ge) impossible
    have y_ge : (16 : ℤ) ≤ y := by omega
    have y_sq : (256 : ℤ) ≤ (y : ℤ) ^ 2 := by
      nlinarith only [mul_nonneg (show 0 ≤ (y : ℤ) - 16 by omega)
        (show 0 ≤ (y : ℤ) + 16 by omega)]
    have lower_sq : (3798 * (y : ℤ)) ^ 2 < (60 * x) ^ 2 := by
      nlinarith only [norm_eq, sq_nonneg (y : ℤ)]
    have upper_sq : (60 * x) ^ 2 < (3800 * (y : ℤ)) ^ 2 := by
      nlinarith only [norm_eq, y_sq]
    have lower : 3798 * (y : ℤ) < 60 * x := by
      have lt := abs_lt_of_sq_lt_sq lower_sq (show 0 ≤ 60 * x by positivity)
      simpa only [abs_of_nonneg (show 0 ≤ 3798 * (y : ℤ) by positivity)] using lt
    have upper : 60 * x < 3800 * (y : ℤ) := by
      have lt := abs_lt_of_sq_lt_sq upper_sq
        (show 0 ≤ 3800 * (y : ℤ) by positivity)
      simpa only [abs_of_nonneg (show 0 ≤ 60 * x by positivity)] using lt
    let X := 3799 * x - 4009 * 60 * (y : ℤ)
    let s := 3799 * (y : ℤ) - 60 * x
    have abs_drop : |s| < (y : ℤ) := by
      apply abs_lt.mpr
      dsimp [s]
      constructor <;> linarith only [lower, upper]
    have drop : s.natAbs < y := by
      exact_mod_cast (show (s.natAbs : ℤ) < (y : ℤ) by
        simpa only [Int.natCast_natAbs] using abs_drop)
    have unit_norm : X ^ 2 - 4009 * s ^ 2 = 536 := by
      dsimp [X, s]
      linear_combination norm_eq
    have next_norm : |X| ^ 2 - 4009 * (s.natAbs : ℤ) ^ 2 = 536 := by
      simpa only [Int.natCast_natAbs, sq_abs] using unit_norm
    exact ih s.natAbs drop |X| (abs_nonneg _) next_norm

/-- The Pell-type norm equation for the jump has no integral solution. -/
theorem no_integer_norm_536 (x y : ℤ) : x ^ 2 - 4009 * y ^ 2 ≠ 536 := by
  intro norm_eq
  have normalized : |x| ^ 2 - 4009 * (y.natAbs : ℤ) ^ 2 = 536 := by
    simpa only [Int.natCast_natAbs, sq_abs] using norm_eq
  exact no_nonnegative_solution y.natAbs |x| (abs_nonneg _) normalized

/-- Derive the same norm obstruction from the literal prime prefixes. -/
theorem no_square_norm_at_67 (x y : ℤ) :
    x ^ 2 - (8 * primes (61 : ℤ) + 1) * y ^ 2 ≠
      8 * (primes (67 : ℤ) - primes (61 : ℤ)) := by
  rw [show primes (61 : ℤ) = 501 by decide, show primes (67 : ℤ) = 568 by decide]
  change x ^ 2 - 4009 * y ^ 2 ≠ 536
  exact no_integer_norm_536 x y

#print axioms no_integer_norm_536
#print axioms no_square_norm_at_67

end OMA.S_mo_212985.JumpNorm67
