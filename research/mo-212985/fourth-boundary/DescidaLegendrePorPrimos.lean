import SomaCrivoLegendre

namespace OMA.S_mo_212985.RoughRecursion

open LegendreSieve
open scoped BigOperators

/-- Sum of the integers from two through the cutoff, before sieving. -/
def initial (v : ℕ) := v * (v + 1) / 2 - 1

private theorem initial_eq (v : ℕ) : initial v = S v 2 := by
  cases v with
  | zero => rw [S_initial]; decide
  | succ v => exact (S_initial_formula (by omega)).symm

def primePrefix (x : ℕ) := ∑ p ∈ x.primesLE, p

theorem small_prefix (v p : ℕ) (small : v < p) :
    S v p = primePrefix v :=
  S_terminal (lt_of_lt_of_le small (Nat.le_mul_self p))

theorem general_step (v p : ℕ) (hp : p.Prime) :
    S v (p+1) = S v p - p * (S (v/p) p - primePrefix (p-1)) := by
  by_cases square : p*p ≤ v
  · rw [S_step hp square, small_prefix (p-1) p (by have := hp.two_le; omega)]
  · have q : v/p < p := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)
    have small := small_prefix (v/p) p q
    have sub : (v/p).primesLE ⊆ (p-1).primesLE := by
      intro j hj
      obtain ⟨le, prime⟩ := Nat.mem_primesLE.mp hj
      exact Nat.mem_primesLE.mpr ⟨by omega,prime⟩
    have le : primePrefix (v/p) ≤ primePrefix (p-1) := Finset.sum_le_sum_of_subset sub
    rw [S_step_of_lt_square (by omega), small, Nat.sub_eq_zero_of_le le, Nat.mul_zero, Nat.sub_zero]

def smallStep (f : ℕ → ℕ) (p before v : ℕ) := f v - p * (f (v/p) - before)

/-- Four Legendre steps, retaining the primes themselves. -/
def wheel (v : ℕ) :=
  smallStep (smallStep (smallStep (smallStep initial 2 0) 3 2) 5 5) 7 10 v

theorem wheel_eq (v : ℕ) : wheel v = S v 8 := by
  have two (x : ℕ) : smallStep initial 2 0 x = S x 3 := by
    rw [general_step x 2 (by decide)]
    simp only [smallStep, initial_eq]
    rfl
  have three (x : ℕ) : smallStep (smallStep initial 2 0) 3 2 x = S x 4 := by
    rw [general_step x 3 (by decide)]
    simp only [smallStep, ← two]
    rfl
  have five (x : ℕ) : smallStep (smallStep (smallStep initial 2 0) 3 2) 5 5 x = S x 6 := by
    rw [general_step x 5 (by decide)]
    change _ = S x (4+1) - 5 * (S (x/5) (4+1) - primePrefix 4)
    rw [S_step_of_not_prime (show ¬Nat.Prime 4 by decide), S_step_of_not_prime (show ¬Nat.Prime 4 by decide)]
    rw [← three, ← three]
    rfl
  rw [show (8:ℕ)=7+1 by decide, general_step v 7 (by decide)]
  change _ = S v (6+1) - 7 * (S (v/7) (6+1) - primePrefix 6)
  rw [S_step_of_not_prime (show ¬Nat.Prime 6 by decide), S_step_of_not_prime (show ¬Nat.Prime 6 by decide)]
  rw [← five, ← five]
  rfl

/-- Primes sieved after 7 and before the upper bound 8 + levels. -/
def descending : ℕ → List ℕ
  | 0 => []
  | k+1 => if (8+k).Prime then (8+k)::descending k else descending k

def eval (oracle : ℕ → ℕ) : List ℕ → ℕ → ℕ
  | [], v => wheel v
  | p::rest, v =>
    if v < p*p then oracle v
    else eval oracle rest v - p * (eval oracle rest (v/p) - oracle (p-1))

theorem eval_correct (oracle : ℕ → ℕ) (levels : ℕ) (bound : ℕ)
    (limit : (8+levels)*(8+levels) ≤ bound)
    (data : ∀ x, x ≤ bound → oracle x = primePrefix x) :
    ∀ v, eval oracle (descending levels) v = S v (8+levels) := by
  induction levels with
  | zero => exact wheel_eq
  | succ k ih =>
    have smaller : (8+k)*(8+k) ≤ bound :=
      (Nat.mul_le_mul (by omega : 8+k ≤ 8+(k+1)) (by omega : 8+k ≤ 8+(k+1))).trans limit
    intro v
    simp only [descending]
    split
    next pos =>
      simp only [eval]
      split
      next small =>
        have h := Nat.mul_le_mul (by omega : 8+k ≤ 8+(k+1)) (by omega : 8+k ≤ 8+(k+1))
        rw [data v (by omega)]
        exact (S_terminal (v:=v) (p:=8+(k+1)) (by omega)).symm
      next large =>
        rw [ih smaller, ih smaller, data (8+k-1) (by have := Nat.le_mul_self (8+k); omega)]
        exact (general_step v (8+k) pos).symm
    next neg =>
      rw [ih smaller]
      exact (S_step_of_not_prime (v:=v) neg).symm

#print axioms wheel_eq
#print axioms eval_correct

end OMA.S_mo_212985.RoughRecursion
