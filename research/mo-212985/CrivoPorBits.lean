import MascaraDeMultiplos
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

namespace OMA.S_mo_212985.BitSieve

/-- A row starts at bit zero. Shifting it by the residue of the first
integer gives the multiples of its prime at their positions in a block. -/
def rowTable (width : ℕ) (qs : List ℕ) : List (ℕ × ℕ) :=
  qs.map fun q => (q, multipleMask q (width / q + 2))

def compositeMask (first : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (q, row) :: rows =>
      (row >>> (first % q)) ||| compositeMask first rows

theorem testBit_compositeMask {qs : List ℕ} {first width i : ℕ}
    (pos : ∀ q ∈ qs, 0 < q) (hi : i < width) :
    (compositeMask first (rowTable width qs)).testBit i = true ↔
      ∃ q ∈ qs, q ∣ first + i := by
  induction qs with
  | nil => simp [rowTable, compositeMask]
  | cons q qs ih =>
    have hq : 0 < q := pos q (by simp)
    have htail : ∀ r ∈ qs, 0 < r := fun r hr => pos r (by simp [hr])
    have hmod := Nat.mod_lt first hq
    have wmod := Nat.mod_lt width hq
    have division := Nat.mod_add_div width q
    have length : first % q + i < q * (width / q + 2) := by
      rw [Nat.mul_add]
      omega
    have divides : q ∣ first % q + i ↔ q ∣ first + i := by
      simp only [Nat.dvd_iff_mod_eq_zero]
      rw [Nat.add_mod first i q, Nat.add_mod (first % q) i q, Nat.mod_mod]
    simp [rowTable, compositeMask, Nat.testBit_shiftRight, testBit_multipleMask hq,
      length, divides, ← ih htail]

def primesThrough (r : ℕ) : List ℕ :=
  (List.range (r+1)).filter fun q => decide q.Prime

theorem mem_primesThrough {q r : ℕ} :
    q ∈ primesThrough r ↔ q.Prime ∧ q ≤ r := by
  simp [primesThrough, and_comm]

/-- The first integer of the block exceeds the sieve primes. Every
composite before the next square has a prime divisor in the table. -/
theorem prime_iff_unmarked {r first width i : ℕ} {rows : List (ℕ × ℕ)}
    (table : rows = rowTable width (primesThrough r))
    (lo : r < first) (start : 1 < first) (hi : first+width ≤ (r+1)^2)
    (mem : i < width) :
    (compositeMask first rows).testBit i = false ↔ (first+i).Prime := by
  subst rows
  have char := testBit_compositeMask (qs := primesThrough r) (first := first)
    (fun q h => (mem_primesThrough.mp h).1.pos) mem
  constructor
  · intro h
    by_contra hn
    let n := first+i
    have hn0 : 1 < n := by dsimp [n]; omega
    have prime := Nat.minFac_prime (show n≠1 by omega)
    have sq := Nat.minFac_sq_le_self (show 0<n by omega) hn
    have bound : n.minFac ≤ r := by
      by_contra! above
      have bad := Nat.pow_le_pow_left (show r+1 ≤ n.minFac by omega) 2
      dsimp [n] at sq bad ⊢
      omega
    have marked := char.mpr ⟨n.minFac, mem_primesThrough.mpr ⟨prime,bound⟩, Nat.minFac_dvd n⟩
    simp [h] at marked
  · intro hp
    cases h : (compositeMask first (rowTable width (primesThrough r))).testBit i with
    | false => rfl
    | true =>
      obtain ⟨q, hq, factor⟩ := char.mp h
      obtain ⟨pq, bound⟩ := mem_primesThrough.mp hq
      have eq := (Nat.dvd_prime hp).mp factor
      have := pq.two_le
      omega

end OMA.S_mo_212985.BitSieve
