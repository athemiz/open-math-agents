import Mathlib.NumberTheory.Pell
import Mathlib.Tactic

namespace OMA.S_mo_212985.PellCandidates

inductive Family | square | three | five | six | seven
  deriving DecidableEq, Repr

def part : Family → ℤ
  | .square => 1 | .three => 3 | .five => 5 | .six => 6 | .seven => 7

def seedX : Family → ℤ
  | .square => 3 | .three => 5 | .five => 19 | .six => 7 | .seven => 15

def seedY : Family → ℤ
  | .square => 1 | .three => 1 | .five => 3 | .six => 1 | .seven => 2

def count : Family → ℕ
  | .square => 20 | .three => 15 | .five => 9 | .six => 13 | .seven => 10

def bound : ℤ := 10 ^ 30

def seed (f : Family) : Pell.Solution₁ (8 * part f) :=
  Pell.Solution₁.mk (seedX f) (seedY f) (by cases f <;> decide)

def orbit (f : Family) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n+1 =>
    let z := orbit f n
    (z.1 * seedX f + 8 * part f * (z.2 * seedY f), z.1 * seedY f + z.2 * seedX f)

theorem orbit_eq_pow (f : Family) (n : ℕ) :
    orbit f n = (((seed f) ^ n).x, ((seed f) ^ n).y) := by
  induction n with
  | zero => simp [orbit]
  | succ n ih => simp [orbit, ih, pow_succ, seed, Pell.Solution₁.x_mul, Pell.Solution₁.y_mul]

private theorem fundamental (f : Family) : Pell.IsFundamental (seed f) := by
  refine ⟨?_, ?_, ?_⟩
  · cases f <;> decide
  · cases f <;> decide
  · intro b hx
    change seedX f ≤ b.x
    by_contra! hsmall
    have hnorm := b.prop
    generalize b.x = x at hx hsmall hnorm
    generalize b.y = y at hnorm
    cases f <;> norm_num [seedX, part] at hsmall hnorm <;>
      interval_cases x <;> norm_num at hnorm <;>
      first | omega | (have hy : -3 ≤ y ∧ y ≤ 3 := by
                          constructor <;> by_contra! h <;> nlinarith [sq_nonneg (y+3), sq_nonneg (y-3)])
                      obtain ⟨hl, hr⟩ := hy
                      interval_cases y <;> norm_num at hnorm

private theorem part_pos (f : Family) : 0 < part f := by cases f <;> decide

theorem covers_before (f : Family) (last : ℕ) (t y : ℤ) (ht : 0 < t) (hy : 0 < y)
    (htri : t*(t+1) = 2 * part f * y^2)
    (hbound : part f * y^2 < part f * (orbit f (last + 1)).2 ^ 2) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ last ∧ orbit f n = (2*t+1, y) := by
  let b : Pell.Solution₁ (8 * part f) := Pell.Solution₁.mk (2*t+1) y (by nlinarith [htri])
  obtain ⟨n, hn⟩ := (fundamental f).eq_pow_of_nonneg (a := b)
    (show 0 < 2*t+1 by omega) (show 0 ≤ y by omega)
  have hxy : orbit f n = (2*t+1, y) := by rw [orbit_eq_pow, ← hn]; rfl
  refine ⟨n, ?_, ?_, hxy⟩
  · cases n with
    | zero =>
      have hz : (0 : ℤ) = y := congrArg Prod.snd hxy
      omega
    | succ n => omega
  · by_contra! hc
    have hi : ((last + 1 : ℕ) : ℤ) ≤ (n : ℤ) := by exact_mod_cast hc
    have hm := (fundamental f).y_strictMono.monotone hi
    simp only [zpow_natCast] at hm
    have hpos : 0 ≤ ((seed f) ^ (last + 1)).y := by
      have h := (fundamental f).y_strictMono.monotone
        (show (0 : ℤ) ≤ ((last + 1 : ℕ) : ℤ) by positivity)
      simpa only [zpow_zero, Pell.Solution₁.y_one, zpow_natCast] using h
    rw [orbit_eq_pow] at hbound
    rw [← hn] at hm
    change ((seed f) ^ (last + 1)).y ≤ y at hm
    have hsq := mul_self_le_mul_self hpos hm
    have hval := mul_le_mul_of_nonneg_left hsq (part_pos f).le
    nlinarith

theorem twice_square_impossible (t y : ℤ) (ht : 0 < t) (hy : 0 < y) :
    t*(t+1) ≠ 4*y^2 := by
  intro h
  by_cases hle : 2*t+1 ≤ 4*y
  · nlinarith [mul_self_le_mul_self (by omega : 0 ≤ 2*t+1) hle]
  · have hlt : 4*y+1 ≤ 2*t+1 := by omega
    nlinarith [mul_self_le_mul_self (by omega : 0 ≤ 4*y+1) hlt]

#print axioms covers_before
#print axioms twice_square_impossible

end OMA.S_mo_212985.PellCandidates
