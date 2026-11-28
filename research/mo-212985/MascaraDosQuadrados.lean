import CrivoPorBits
import Mathlib.Data.Nat.Squarefree

namespace OMA.S_mo_212985.TerminalParity

open BitSieve

private def squareModuli (radius : ℕ) : List ℕ :=
  (primesThrough radius).map fun p => p * p

/-- A set bit records a multiple of a square of a prime at most `radius`. -/
def squareCompositeMask (first width radius : ℕ) : ℕ :=
  compositeMask first (rowTable width (squareModuli radius)) % 2 ^ width

/-- Interpret a bit of a composite-square mask as a squarefreeness flag. -/
def squarefreeMaskBit (mask i : ℕ) : Bool := !(mask.testBit i)

private theorem mem_squareModuli {q radius : ℕ} :
    q ∈ squareModuli radius ↔ ∃ p : ℕ, p.Prime ∧ p ≤ radius ∧ p * p = q := by
  simp only [squareModuli, List.mem_map, mem_primesThrough]
  constructor
  · rintro ⟨p, ⟨hp, hr⟩, rfl⟩
    exact ⟨p, hp, hr, rfl⟩
  · rintro ⟨p, hp, hr, rfl⟩
    exact ⟨p, ⟨hp, hr⟩, rfl⟩

/-- The mask checks squarefreeness throughout any positive interval below
the square of `radius + 1`. -/
theorem squarefree_iff_unmarked_square {first width radius i : ℕ}
    (hfirst : 0 < first) (hwidth : first + width ≤ (radius + 1) ^ 2) (hi : i < width) :
    (squareCompositeMask first width radius).testBit i = false ↔ Squarefree (first + i) := by
  have hpos : ∀ q ∈ squareModuli radius, 0 < q := by
    intro q hq
    obtain ⟨p, hp, _, rfl⟩ := mem_squareModuli.mp hq
    exact Nat.mul_pos hp.pos hp.pos
  have hchar : (squareCompositeMask first width radius).testBit i = true ↔
      ∃ q ∈ squareModuli radius, q ∣ first + i := by
    simpa [squareCompositeMask, Nat.testBit_mod_two_pow, hi] using
      (testBit_compositeMask (first := first) hpos hi)
  rw [Nat.squarefree_iff_prime_squarefree]
  constructor
  · intro h p hp hpdiv
    have hsq : p * p ≤ first + i := Nat.le_of_dvd (by omega) hpdiv
    have hpR : p ≤ radius := by
      by_contra! above
      have hle : radius + 1 ≤ p := by omega
      have bigger : (radius + 1) * (radius + 1) ≤ p * p := Nat.mul_le_mul hle hle
      have smaller : first + i < (radius + 1) * (radius + 1) := by
        rw [pow_two] at hwidth
        omega
      exact (not_lt_of_ge bigger) (hsq.trans_lt smaller)
    have hit := hchar.mpr ⟨p * p, mem_squareModuli.mpr ⟨p, hp, hpR, rfl⟩, hpdiv⟩
    simp [h] at hit
  · intro h
    cases marked : (squareCompositeMask first width radius).testBit i with
    | false => rfl
    | true =>
      obtain ⟨q, hq, hdvd⟩ := hchar.mp marked
      obtain ⟨p, hp, _, rfl⟩ := mem_squareModuli.mp hq
      exact (h p hp hdvd).elim

/-- A bit lookup in a certified mask computes the corresponding proposition. -/
theorem squarefreeMaskBit_eq_decide {first width radius i mask : ℕ}
    (cert : mask = squareCompositeMask first width radius)
    (hfirst : 0 < first) (hwidth : first + width ≤ (radius + 1) ^ 2) (hi : i < width) :
    squarefreeMaskBit mask i = decide (Squarefree (first + i)) := by
  subst mask
  have flag := squarefree_iff_unmarked_square hfirst hwidth hi
  by_cases hs : Squarefree (first + i)
  · simp [squarefreeMaskBit, flag.mpr hs, hs]
  · have hmarked : (squareCompositeMask first width radius).testBit i = true := by
      cases test : (squareCompositeMask first width radius).testBit i with
      | false => exact (hs (flag.mp test)).elim
      | true => rfl
    simp [squarefreeMaskBit, hmarked, hs]

/-- A contiguous slice of a certified mask keeps the squarefreeness flags. -/
theorem squarefreeMaskSliceBit_eq_decide {base total radius offset width i mask : ℕ}
    (cert : mask = squareCompositeMask base total radius)
    (hbase : 0 < base) (htotal : base + total ≤ (radius + 1) ^ 2)
    (hslice : offset + width ≤ total) (hi : i < width) :
    squarefreeMaskBit ((mask >>> offset) % 2 ^ width) i = decide (Squarefree (base + offset + i)) := by
  have bit := squarefreeMaskBit_eq_decide (i := offset + i) cert hbase htotal (by omega)
  simpa [squarefreeMaskBit, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, hi,
    Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using bit

end OMA.S_mo_212985.TerminalParity

#print axioms OMA.S_mo_212985.TerminalParity.squarefreeMaskBit_eq_decide
#print axioms OMA.S_mo_212985.TerminalParity.squarefreeMaskSliceBit_eq_decide
