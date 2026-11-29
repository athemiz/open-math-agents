import SomaDaMascaraPrima

namespace OMA.S_mo_212985.FourthPrefixTable

open Progress BitSieve

def digit (packed i : ℕ) : ℕ := lowBits (packed >>> (40 * i)) 40

def sliceWeight (a depth mask offset width : ℕ) : ℕ :=
  primeMaskWeight (a + offset) width depth (lowBits (mask >>> offset) width)

def check (a width depth slots mask packed : ℕ) : Bool :=
  (List.range slots).all fun i =>
    decide (digit packed (i + 1) = digit packed i + sliceWeight a depth mask (i * width) width)

def value (a width depth mask packed x : ℕ) : ℕ :=
  let i := (x - a) / width
  digit packed i + sliceWeight a depth mask (i * width) ((x - a) % width)

theorem slots_sound {r a width depth bigWidth slots mask packed : ℕ}
    {rows : List (ℕ × ℕ)} (table : rows = rowTable bigWidth (primesThrough r))
    (lo : r ≤ a) (a0 : 0 < a) (square : a + 1 + bigWidth ≤ (r + 1) ^ 2)
    (m_eq : mask = lowBits (compositeMask (a + 1) rows) bigWidth)
    (depthOK : width ≤ 2 ^ depth) (fit : slots * width ≤ bigWidth)
    (base : primes (a : ℤ) = digit packed 0)
    (tested : check a width depth slots mask packed = true) (i : ℕ) (bound : i ≤ slots) :
    primes ((a + i * width : ℕ) : ℤ) = digit packed i := by
  induction i with
  | zero => simpa using base
  | succ i ih =>
    have i_lt : i < slots := by omega
    have fitStep : i * width + width ≤ bigWidth := by
      rw [← Nat.succ_mul]
      exact (Nat.mul_le_mul_right width bound).trans fit
    have theStep := aggregate_segment (a := a) (offset := i * width) (k := width) (depth := depth)
      table lo a0 (by simpa [pow_two] using square) m_eq fitStep depthOK rfl rfl
    have checked := List.all_eq_true.mp tested i (List.mem_range.mpr i_lt)
    have equal : digit packed (i + 1) = digit packed i + sliceWeight a depth mask (i * width) width :=
      of_decide_eq_true checked
    rw [Nat.succ_mul, ← Nat.add_assoc, theStep, ih (by omega), equal, Nat.cast_add]
    rfl

theorem value_sound {r a width depth bigWidth slots mask packed x : ℕ}
    {rows : List (ℕ × ℕ)} (table : rows = rowTable bigWidth (primesThrough r))
    (lo : r ≤ a) (a0 : 0 < a) (square : a + 1 + bigWidth ≤ (r + 1) ^ 2)
    (m_eq : mask = lowBits (compositeMask (a + 1) rows) bigWidth)
    (width0 : 0 < width) (depthOK : width ≤ 2 ^ depth) (fit : slots * width ≤ bigWidth)
    (base : primes (a : ℤ) = digit packed 0)
    (tested : check a width depth slots mask packed = true)
    (ax : a ≤ x) (xmax : x ≤ a + slots * width) :
    primes (x : ℤ) = value a width depth mask packed x := by
  let i := (x - a) / width
  let j := (x - a) % width
  have small : j < width := Nat.mod_lt _ width0
  have layout : j + i * width = x - a := by
    simpa only [i, j, Nat.mul_comm] using Nat.mod_add_div (x - a) width
  have ix : a + i * width + j = x := by omega
  have iBound : i ≤ slots := by
    by_contra! large
    have tooBig := Nat.mul_lt_mul_of_pos_right large width0
    omega
  have howFar : i * width + j ≤ bigWidth := by omega
  have theStep := aggregate_segment (a := a) (offset := i * width) (k := j) (depth := depth)
    table lo a0 (by simpa [pow_two] using square) m_eq howFar (small.le.trans depthOK) rfl rfl
  rw [ix, slots_sound table lo a0 square m_eq depthOK fit base tested i iBound] at theStep
  simpa only [value, sliceWeight, Nat.cast_add] using theStep

#print axioms slots_sound
#print axioms value_sound

end OMA.S_mo_212985.FourthPrefixTable
