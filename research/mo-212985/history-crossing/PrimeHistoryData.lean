import FourthMeissel

namespace OMA.S_mo_212985.PrimeHistory

open Progress FourthMeissel

/-- At two consecutive primes, the indicated prime is the only new summand. -/
theorem primePrefix_at_next {r p : ℕ} (pPrime : p.Prime) (rp : r < p)
    (gap : ∀ q : ℕ, r < q → q < p → ¬ q.Prime) :
    primePrefix p = primePrefix r + p := by
  have sets : p.primesLE = insert p r.primesLE := by
    ext q
    simp only [Nat.mem_primesLE, Finset.mem_insert]
    constructor
    · rintro ⟨le, prime⟩
      by_cases eq : q = p
      · exact Or.inl eq
      · exact Or.inr ⟨by by_contra! gt; exact gap q gt (by omega) prime, prime⟩
    · rintro (rfl | ⟨le, prime⟩)
      · exact ⟨le_rfl, pPrime⟩
      · exact ⟨le.trans rp.le, prime⟩
  have fresh : p ∉ r.primesLE := fun h => (not_le_of_gt rp) (Nat.mem_primesLE.mp h).1
  simp [primePrefix, sets, Finset.sum_insert fresh, Nat.add_comm]

theorem primePrefix_before {r : ℕ} (rPrime : r.Prime) :
    primePrefix r = primePrefix (r - 1) + r :=
  primePrefix_at_next rPrime (by have := rPrime.pos; omega) (by intro q lo hi; omega)

private theorem prefix_mono : Monotone primePrefix := by
  intro a b le
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro q member
    have pair := Nat.mem_primesLE.mp member
    exact Nat.mem_primesLE.mpr ⟨pair.1.trans le, pair.2⟩
  · intro q _ _
    omega

/-- The original prime-prefix set has just its upper endpoint in this jump. -/
theorem mem_primeSums_in_jump {y p r : ℕ} (pPrime : p.Prime)
    (gap : ∀ q : ℕ, r < q → q < p → ¬ q.Prime)
    (lower : primePrefix r < y) (upper : y ≤ primePrefix p) :
    (y : ℤ) ∈ primeSums ↔ y = primePrefix p := by
  constructor
  · rintro ⟨z, hz, sumEq⟩
    have natPositive := hz.pos
    have cast : (z.toNat : ℤ) = z := Int.toNat_of_nonneg (by omega)
    change (y : ℤ) = primes z at sumEq
    rw [← cast, ← cast_primePrefix] at sumEq
    have eq : y = primePrefix z.toNat := by exact_mod_cast sumEq
    by_cases high : p ≤ z.toNat
    · have h := prefix_mono high
      omega
    · have le : z.toNat ≤ r := by by_contra! gt; exact gap _ gt (by omega) hz
      have h := prefix_mono le
      omega
  · rintro rfl
    refine ⟨(p : ℤ), by simpa using pPrime, ?_⟩
    exact cast_primePrefix p

/-- Product tests at the two actual prime prefixes strictly before the jump. -/
def matchesPredecessors (y p r : ℕ) : Prop :=
  IsSquare ((8 * (y - p - r) + 1) * (8 * primePrefix (r - 1) + 1)) ∧
  IsSquare ((8 * (y - p) + 1) * (8 * primePrefix r + 1))

#print axioms primePrefix_at_next
#print axioms mem_primeSums_in_jump

end OMA.S_mo_212985.PrimeHistory
