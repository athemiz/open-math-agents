import NormasDosPrefixosOficiais
import PotenciasPrimasNaJanela

namespace OMA.S_mo_212985.OfficialIntervalNorms

open Progress TwoSquareTest IntervalNorms TerminalPrimePower
open Lean Elab Term

private def importedPrivate (modules : List Name) (declaration : Name) : TermElabM Expr := do
  let env ← getEnv
  let some name := (modules.map fun m => mkPrivateNameCore m declaration).find? env.contains |
    throwError "missing declaration {declaration}"
  return mkConst name

local elab "checked_decl " suffix:ident : term =>
  importedPrivate
    [`PotenciasPrimasNaJanela, `work.PotenciasPrimasNaJanela, `outputs.PotenciasPrimasNaJanela]
    (`OMA.S_mo_212985.TerminalPrimePower ++ suffix.getId)

local elab "official_decl " suffix:ident : term =>
  importedPrivate
    [`NormasDosPrefixosOficiais, `work.NormasDosPrefixosOficiais, `outputs.NormasDosPrefixosOficiais]
    (`OMA.S_mo_212985.OfficialIntervalNorms ++ suffix.getId)

private theorem sum_8539 : primes ((8539 : ℕ) : ℤ) = 4218060 :=
  (checked_decl checked8539).1.symm

private theorem sum_3114 : primes ((3114 : ℕ) : ℤ) = 633492 :=
  (checked_decl checked3114).1.symm

private theorem sum_3115 : primes ((3115 : ℕ) : ℤ) = 633492 := by
  have composite : ¬ (3115 : ℕ).Prime := by
    intro prime
    have divides : (5 : ℕ) ∣ 3115 := ⟨623, by decide⟩
    rcases (Nat.dvd_prime prime).mp divides with one | itself <;> omega
  have equal : Nat.primesLE 3115 = Nat.primesLE 3114 := by
    ext n
    simp only [Nat.mem_primesLE]
    constructor
    · rintro ⟨bound, prime⟩
      have different : n ≠ 3115 := fun equal => composite (equal ▸ prime)
      exact ⟨by omega, prime⟩
    · rintro ⟨bound, prime⟩
      exact ⟨by omega, prime⟩
  rw [primes_eq_sum_primesLE, equal, ← primes_eq_sum_primesLE]
  exact sum_3114

theorem endpoint_of_prime_8539 : endpoint (primes ((8539 : ℕ) : ℤ)) = 3115 := by
  rw [sum_8539]
  refine (official_decl endpoint_from_bracket) (a := 3114) ?_ ?_
  · have triangular := twice_total 3114
    change 2 * total ((3114 : ℕ) : ℤ) = 9700110 at triangular
    have parts := partition ((3114 : ℕ) : ℤ)
    rw [sum_3114] at parts
    omega
  · change (4218060 : ℤ) ≤ others ((3115 : ℕ) : ℤ)
    have triangular := twice_total 3115
    change 2 * total ((3115 : ℕ) : ℤ) = 9706340 at triangular
    have parts := partition ((3115 : ℕ) : ℤ)
    rw [sum_3115] at parts
    omega

/-- Apply the norm obstruction using the existing checked prime sums. -/
theorem reject_prime_8539_by_norm :
    ¬ (squareTest (primes ((8539 : ℕ) : ℤ)) ∧
      squareTest (primes ((8539 : ℕ) : ℤ) +
        primes (endpoint (primes ((8539 : ℕ) : ℤ)) : ℤ))) := by
  rw [endpoint_of_prime_8539, sum_8539, sum_3115]
  rintro ⟨⟨x, first⟩, ⟨y, second⟩⟩
  exact reject_8539 first second

#print axioms endpoint_of_prime_8539
#print axioms reject_prime_8539_by_norm

end OMA.S_mo_212985.OfficialIntervalNorms
