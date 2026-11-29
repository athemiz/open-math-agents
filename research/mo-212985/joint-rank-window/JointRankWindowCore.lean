import WindowTransferCore
import PrimeWindowTest

namespace OMA.S_mo_212985.JointRankWindow

open Progress NonprimeWindow PrimeWindow

/-- Closed formula used to evaluate triangular differences in the kernel. -/
def triangularValue (j : ℕ) : ℤ := (j : ℤ) * (j + 1) / 2

theorem triangularValue_eq_total (j : ℕ) : triangularValue j = total (j : ℤ) := by
  unfold triangularValue
  have := twice_total j
  omega

def upperViable (n R : ℕ) (y : ℤ) (j : ℕ) : Bool :=
  upperPossible n R (triangularValue j - y)

def jointUp (b t n R : ℕ) (y : ℤ) (s : ℕ) : Bool :=
  possibleUp b t s && upperViable n R y (t + s)

def jointDown (b t n R : ℕ) (y : ℤ) (s : ℕ) : Bool :=
  possibleDown b t s && upperViable n R y (t - s)

private theorem prime_mono_nat : Monotone (fun n : ℕ => primes (n : ℤ)) := by
  intro a b order
  obtain ⟨k, lower, _⟩ := prime_difference_bounds order
  have nonnegative : 0 ≤ (a : ℤ) * k := by positivity
  change primes (a : ℤ) ≤ primes (b : ℤ)
  linarith only [lower, nonnegative]

private theorem triangle_strict : StrictMono (fun j : ℕ => total (j : ℤ)) := by
  intro a b order
  have positive : 0 < ((b : ℤ) - a) * ((b : ℤ) + a + 1) :=
    mul_pos (by omega) (by positivity)
  show total (a : ℤ) < total (b : ℤ)
  nlinarith only [positive, twice_total a, twice_total b]

/-- Strict interior values have their prime witnesses within the two remote cuts. -/
theorem upperViable_of_bracket {n R j lo hi : ℕ} {y : ℤ}
    (npos : 0 < n) (radius : R < n) (center : primes (n : ℤ) = y)
    (left : primes ((n - R : ℕ) : ℤ) ≤ total (lo : ℤ))
    (right : total (hi : ℤ) ≤ primes ((n + R : ℕ) : ℤ))
    (jlo : lo < j) (jhi : j < hi) (hit : total (j : ℤ) ∈ primeSums) :
    upperViable n R y j = true := by
  obtain ⟨z, prime, prefixEq⟩ := hit
  have zpos : 0 ≤ z := by
    have := prime.two_le
    omega
  let q := z.toNat
  have cast_q : (q : ℤ) = z := Int.toNat_of_nonneg zpos
  change total (j : ℤ) = primes z at prefixEq
  rw [← cast_q] at prefixEq
  have lower : n - R ≤ q := by
    by_contra! small
    have monotone := prime_mono_nat small.le
    have inside := triangle_strict jlo
    change primes (q : ℤ) ≤ primes ((n - R : ℕ) : ℤ) at monotone
    change total (lo : ℤ) < total (j : ℤ) at inside
    linarith only [monotone, inside, prefixEq, left]
  have upper : q ≤ n + R := by
    by_contra! large
    have monotone := prime_mono_nat large.le
    have inside := triangle_strict jhi
    change primes ((n + R : ℕ) : ℤ) ≤ primes (q : ℤ) at monotone
    change total (j : ℤ) < total (hi : ℤ) at inside
    linarith only [monotone, inside, prefixEq, right]
  unfold upperViable
  apply upperPossible_of_value npos radius lower upper
  rw [triangularValue_eq_total, prefixEq, center]

/-- Combining the two rank tests excludes all interior values of the open window. -/
theorem no_hits_of_mass_bounds {b t n R down up : ℕ} {y leftMass rightMass : ℤ}
    (base : 4 ≤ b) (bottom : 4 ≤ t - down) (leftIndex : down ≤ t)
    (np : ¬ b.Prime) (anchor : others (b : ℤ) = total (t : ℤ))
    (skipped : total (t : ℤ) ∉ primeSums)
    (upSmall : up * (up + 1) < b) (downSmall : down * (down + 1) < b)
    (npos : 0 < n) (radius : R < n) (center : primes (n : ℤ) = y)
    (leftBound : leftMass ≤ primes (n : ℤ) - primes ((n - R : ℕ) : ℤ))
    (rightBound : rightMass ≤ primes ((n + R : ℕ) : ℤ) - primes (n : ℤ))
    (leftBudget : y - leftMass ≤ triangularValue (t - down))
    (rightBudget : triangularValue (t + up) ≤ y + rightMass)
    (upClear : clearBefore (jointUp b t n R y) up = true)
    (downClear : clearBefore (jointDown b t n R y) down = true)
    {x : ℤ} (low : triangularValue (t - down) < x) (high : x < triangularValue (t + up)) :
    x ∉ integerSums ∩ nonprimeSums ∩ primeSums := by
  rw [triangularValue_eq_total] at leftBudget rightBudget low high
  have left : primes ((n - R : ℕ) : ℤ) ≤ total ((t - down : ℕ) : ℤ) :=
    by linarith only [center, leftBound, leftBudget]
  have right : total ((t + up : ℕ) : ℤ) ≤ primes ((n + R : ℕ) : ℤ) :=
    by linarith only [center, rightBound, rightBudget]
  exact no_hits_in_window_with base bottom leftIndex np anchor skipped upSmall downSmall
    (fun _ => upperViable_of_bracket npos radius center left right)
    (clearBefore_sound upClear) (clearBefore_sound downClear) low high

#print axioms triangularValue_eq_total
#print axioms upperViable_of_bracket
#print axioms no_hits_of_mass_bounds

end OMA.S_mo_212985.JointRankWindow
