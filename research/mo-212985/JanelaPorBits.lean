import CrivoPorBits
import PrefixosPorBits

namespace OMA.S_mo_212985.BitSieve

open Progress

/-- The sum recorded at an endpoint and the tests passed by every
prime prefix through that endpoint. -/
def Checked (ok : ℕ → Bool) (base sum : ℕ) : Prop :=
  (sum : ℤ) = primes (base : ℤ) ∧
    ∀ n : ℕ, n ≤ base → ok (primes (n : ℤ)).toNat = true

theorem extend_mask {ok : ℕ → Bool} {base start k result mask : ℕ}
    (prev : Checked ok base start)
    (correct : ∀ i < k, mask.testBit i = false ↔ (base+1+i).Prime)
    (run : scan mask ok base k start = some result) :
    Checked ok (base+k) result := by
  have startOK := prev.2 base le_rfl
  rw [← prev.1, Int.toNat_natCast] at startOK
  obtain ⟨last, inside⟩ := scan_sound correct prev.1 startOK run
  refine ⟨last, fun n hn => ?_⟩
  rcases le_total n base with h | h
  · exact prev.2 n h
  · simpa [Nat.add_sub_of_le h] using inside (n-base) (by omega)

theorem extend_checked {ok : ℕ → Bool} {r width base start k result : ℕ}
    {rows : List (ℕ × ℕ)} (table : rows = rowTable width (primesThrough r))
    (prev : Checked ok base start) (lo : r ≤ base) (positive : 0 < base)
    (top : base+1+width ≤ (r+1)^2) (size : k ≤ width)
    (run : scan (compositeMask (base+1) rows) ok base k start = some result) :
    Checked ok (base+k) result :=
  extend_mask prev (fun i h =>
    prime_iff_unmarked (first := base+1) (i := i) table (by omega) (by omega)
      top (show i < width by omega)) run

/-- Chunk lengths may vary, so selected internal endpoints can be
certified along with the final range. The input stores each ending
index and its prime sum. All sums and all tests are checked again. -/
def checkChunks (ok : ℕ → Bool) (r width : ℕ) (rows : List (ℕ × ℕ)) :
    ℕ → ℕ → List (ℕ × ℕ) → Bool
  | _, _, [] => true
  | base, start, (last, result) :: tail =>
      decide (base ≤ last ∧ last-base ≤ width ∧ base+1+width ≤ (r+1)^2) &&
      (scan (compositeMask (base+1) rows) ok base (last-base) start == some result) &&
      checkChunks ok r width rows last result tail

theorem checkChunks_sound {ok : ℕ → Bool} {r width : ℕ} {rows : List (ℕ × ℕ)}
    (table : rows = rowTable width (primesThrough r)) (chunks : List (ℕ × ℕ))
    (base start : ℕ) (lo : r ≤ base) (positive : 0 < base)
    (prev : Checked ok base start) (valid : checkChunks ok r width rows base start chunks = true) :
    Checked ok (chunks.getLastD (base,start)).1 (chunks.getLastD (base,start)).2 := by
  induction chunks generalizing base start with
  | nil => exact prev
  | cons head tail ih =>
    obtain ⟨last,result⟩ := head
    simp only [checkChunks, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at valid
    obtain ⟨⟨⟨le, size, top⟩, run⟩, more⟩ := valid
    have one := extend_checked table prev lo positive top size run
    rw [Nat.add_sub_of_le le] at one
    have rest := ih last result (by omega) (by omega) one more
    cases tail <;> exact rest

/-- A numerical mask is checked once, then its bits can be read directly. -/
def lowBits (n width : ℕ) := n % (1 <<< width)

theorem extend_literal {ok : ℕ → Bool} {r width base start k result mask : ℕ}
    {rows : List (ℕ × ℕ)} (table : rows = rowTable width (primesThrough r))
    (prev : Checked ok base start) (lo : r ≤ base) (positive : 0 < base)
    (top : base+1+width ≤ (r+1)^2) (size : k ≤ width)
    (bits : mask = lowBits (compositeMask (base+1) rows) k)
    (run : scan mask ok base k start = some result) :
    Checked ok (base+k) result := by
  apply extend_mask prev _ run
  intro i hi
  rw [bits,lowBits,Nat.shiftLeft_eq,one_mul,Nat.testBit_mod_two_pow]
  simpa [hi] using prime_iff_unmarked (first := base+1) (i := i) table
    (by omega) (by omega) top (show i < width by omega)

/-- Each entry consists of the endpoint, the sum there, and the lower
bits of the composite mask. These numerical hints shorten reduction. -/
def checkLiteralChunks (ok : ℕ → Bool) (r width : ℕ) (rows : List (ℕ × ℕ)) :
    ℕ → ℕ → List (ℕ × ℕ × ℕ) → Bool
  | _, _, [] => true
  | base, start, (last, result, mask) :: tail =>
      decide (base ≤ last ∧ last-base ≤ width ∧ base+1+width ≤ (r+1)^2) &&
      (mask == lowBits (compositeMask (base+1) rows) (last-base)) &&
      (scan mask ok base (last-base) start == some result) &&
      checkLiteralChunks ok r width rows last result tail

theorem checkLiteralChunks_sound {ok : ℕ → Bool} {r width : ℕ} {rows : List (ℕ × ℕ)}
    (table : rows = rowTable width (primesThrough r)) (chunks : List (ℕ × ℕ × ℕ))
    (base start : ℕ) (lo : r ≤ base) (positive : 0 < base)
    (prev : Checked ok base start)
    (valid : checkLiteralChunks ok r width rows base start chunks = true) :
    Checked ok (chunks.getLastD (base,start,0)).1 (chunks.getLastD (base,start,0)).2.1 := by
  induction chunks generalizing base start with
  | nil => exact prev
  | cons head tail ih =>
    obtain ⟨last,result,mask⟩ := head
    simp only [checkLiteralChunks, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at valid
    obtain ⟨⟨⟨⟨le, size, top⟩, bits⟩, run⟩, more⟩ := valid
    have one := extend_literal table prev lo positive top size bits run
    rw [Nat.add_sub_of_le le] at one
    have rest := ih last result (by omega) (by omega) one more
    cases tail <;> exact rest

end OMA.S_mo_212985.BitSieve
