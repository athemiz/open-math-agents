import FourthMeissel

namespace OMA.S_mo_212985.FourthMeissel

open scoped BigOperators

def evalSlice (v r mask : ℕ) (read : ℕ → ℕ) (first stop : ℕ) : ℕ :=
  ∑ p ∈ Finset.Ico first stop,
    if mask.testBit (p - (r + 1)) = false then p * (read (v / p) - read (p - 1)) else 0

theorem slice_join {v r mask a b c : ℕ} {read : ℕ → ℕ} (ab : a ≤ b) (bc : b ≤ c) :
    evalSlice v r mask read a c = evalSlice v r mask read a b + evalSlice v r mask read b c := by
  unfold evalSlice
  exact (Finset.sum_Ico_consecutive _ ab bc).symm

theorem evalSemiprimes_sound {v r mask stop : ℕ} {read : ℕ → ℕ}
    (endBound : stop = v.sqrt + 1)
    (bits : ∀ p, r < p → p ≤ v.sqrt → (mask.testBit (p - (r + 1)) = false ↔ p.Prime))
    (lo : ∀ p, r < p → p ≤ v.sqrt → read (p - 1) = primePrefix (p - 1))
    (hi : ∀ p, r < p → p ≤ v.sqrt → read (v / p) = primePrefix (v / p)) :
    evalSlice v r mask read (r + 1) stop = semiprimeSum v r := by
  have index : (v.sqrt.primesLE.filter fun p => r < p) =
      (Finset.Ico (r + 1) stop).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primesLE, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨root, prime⟩, cutoff⟩
      exact ⟨⟨cutoff, by omega⟩, prime⟩
    · rintro ⟨⟨cutoff, root⟩, prime⟩
      exact ⟨⟨by omega, prime⟩, cutoff⟩
  unfold evalSlice semiprimeSum
  rw [index, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨cutoff, upper⟩ := Finset.mem_Ico.mp hp
  have root : p ≤ v.sqrt := by omega
  by_cases prime : p.Prime
  · rw [if_pos prime, if_pos ((bits p cutoff root).mpr prime), lo p cutoff root, hi p cutoff root]
  · rw [if_neg prime, if_neg (fun h => prime ((bits p cutoff root).mp h))]

#print axioms evalSemiprimes_sound

end OMA.S_mo_212985.FourthMeissel
