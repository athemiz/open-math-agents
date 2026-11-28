import SegmentosDaMascara
import CotaPonderadaDosPrimos

namespace OMA.S_mo_212985.BitSieve

open Progress

/-- Decode `n` gaps of composite positions from low to high base-512 digits.
A set bit represents the prime immediately following its gap. -/
def gapMask : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, packed => (2 * gapMask n (packed / 512) + 1) <<< (packed % 512)

/-- The number of positions through the last prime described by the gaps. -/
def gapSpan : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, packed => packed % 512 + 1 + gapSpan n (packed / 512)

/-- Visit only the decoded prime positions, checking each new prefix sum. -/
def gapScan (ok : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _, start => some start
  | n + 1, packed, base, start =>
      let prime := base + packed % 512 + 1
      let next := start + prime
      if ok next then gapScan ok n (packed / 512) prime next else none

/-- Invert the composite bits within the slice starting at `offset`. -/
def gapPrimeSlice (mask offset k : ℕ) : ℕ :=
  ((1 <<< k) - 1) ^^^ lowBits (mask >>> offset) k

private theorem testBit_before_gap {n packed i : ℕ} (hi : i < packed % 512) :
    (gapMask (n + 1) packed).testBit i = false := by
  simp [gapMask, not_le_of_gt hi]

private theorem testBit_first_gap (n packed : ℕ) :
    (gapMask (n + 1) packed).testBit (packed % 512) = true := by
  simp only [gapMask, Nat.testBit_shiftLeft, le_refl, decide_true, Nat.sub_self,
    Bool.true_and, Nat.testBit_zero, decide_eq_true_eq]
  omega

private theorem testBit_tail_gap (n packed i : ℕ) :
    (gapMask (n + 1) packed).testBit (packed % 512 + 1 + i) =
      (gapMask n (packed / 512)).testBit i := by
  have hle : packed % 512 ≤ packed % 512 + 1 + i := by omega
  have hsub : packed % 512 + 1 + i - packed % 512 = i + 1 := by omega
  have hdiv : (2 * gapMask n (packed / 512) + 1) / 2 = gapMask n (packed / 512) := by omega
  simp [gapMask, hle, hsub, Nat.testBit_add_one, hdiv]

private theorem testBit_last_gap {n packed : ℕ} (hn : 0 < n) :
    (gapMask n packed).testBit (gapSpan n packed - 1) = true := by
  induction n generalizing packed with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simpa [gapSpan] using testBit_first_gap 0 packed
    | succ n =>
      have positive : 0 < gapSpan (n + 1) (packed / 512) := by
        rw [gapSpan]
        omega
      have index : gapSpan (n + 1 + 1) packed - 1 =
          packed % 512 + 1 + (gapSpan (n + 1) (packed / 512) - 1) := by
        rw [gapSpan]
        omega
      rw [index, testBit_tail_gap]
      exact ih (by omega)

/-- Equality with the prime slice also bounds the total span of the gaps. -/
theorem gapSpan_le_of_mask {n packed mask offset k : ℕ}
    (mask_eq : gapMask n packed = gapPrimeSlice mask offset k) : gapSpan n packed ≤ k := by
  by_cases hn : n = 0
  · simp [hn, gapSpan]
  · by_contra! exceeds
    have hi : ¬ gapSpan n packed - 1 < k := by omega
    have last := testBit_last_gap (packed := packed) (Nat.pos_of_ne_zero hn)
    rw [mask_eq] at last
    simp [gapPrimeSlice, lowBits, Nat.shiftLeft_eq, hi] at last

private theorem primes_flat {base width : ℕ}
    (noPrime : ∀ i < width, ¬ (base + 1 + i).Prime) :
    primes ((base + width : ℕ) : ℤ) = primes (base : ℤ) := by
  have same : Nat.primesLE (base + width) = Nat.primesLE base := by
    ext p
    simp only [Nat.mem_primesLE]
    constructor
    · rintro ⟨upper, hp⟩
      refine ⟨?_, hp⟩
      by_contra! above
      have iWidth : p - base - 1 < width := by omega
      have atIndex : base + 1 + (p - base - 1) = p := by omega
      exact noPrime _ iWidth (by rwa [atIndex])
    · rintro ⟨lower, hp⟩
      exact ⟨by omega, hp⟩
  rw [TerminalPrimePower.primes_eq_sum_primesLE, TerminalPrimePower.primes_eq_sum_primesLE, same]

private theorem extend_composites {ok : ℕ → Bool} {base width start : ℕ}
    (prev : Checked ok base start) (noPrime : ∀ i < width, ¬ (base + 1 + i).Prime) :
    Checked ok (base + width) start := by
  refine ⟨prev.1.trans (primes_flat noPrime).symm, fun p hp => ?_⟩
  by_cases below : p ≤ base
  · exact prev.2 p below
  · have same := primes_flat (width := p - base)
        (fun i hi => noPrime i (by omega))
    rw [Nat.add_sub_of_le (show base ≤ p by omega)] at same
    rw [same]
    exact prev.2 base le_rfl

private theorem extend_prime {ok : ℕ → Bool} {base start : ℕ}
    (prev : Checked ok base start) (prime : (base + 1).Prime)
    (pass : ok (start + (base + 1)) = true) :
    Checked ok (base + 1) (start + (base + 1)) := by
  have fresh : base + 1 ∉ Nat.primesLE base := by simp [Nat.mem_primesLE]
  have step : primes ((base + 1 : ℕ) : ℤ) = primes (base : ℤ) + ((base + 1 : ℕ) : ℤ) := by
    rw [TerminalPrimePower.primes_eq_sum_primesLE, TerminalPrimePower.primes_eq_sum_primesLE,
      Nat.primesLE_succ, if_pos prime, Finset.sum_insert fresh, add_comm]
  have nextSum : ((start + (base + 1) : ℕ) : ℤ) = primes ((base + 1 : ℕ) : ℤ) := by
    rw [Nat.cast_add, prev.1, step]
  refine ⟨nextSum, fun p hp => ?_⟩
  by_cases below : p ≤ base
  · exact prev.2 p below
  · rw [show p = base + 1 by omega, ← nextSum, Int.toNat_natCast]
    exact pass

private theorem gapScan_sound {ok : ℕ → Bool} {n packed base k start result : ℕ}
    (prev : Checked ok base start) (span : gapSpan n packed ≤ k)
    (correct : ∀ i < k, (gapMask n packed).testBit i = true ↔ (base + 1 + i).Prime)
    (run : gapScan ok n packed base start = some result) : Checked ok (base + k) result := by
  induction n generalizing packed base k start with
  | zero =>
    have same : start = result := by simpa [gapScan] using run
    subst result
    apply extend_composites prev
    intro i hi hp
    have hit := (correct i hi).mpr hp
    simp [gapMask] at hit
  | succ n ih =>
    let g := packed % 512
    let prime := base + g + 1
    let next := start + prime
    change g + 1 + gapSpan n (packed / 512) ≤ k at span
    change (if ok next then gapScan ok n (packed / 512) prime next else none) = some result at run
    have pass : ok next = true := by
      by_contra failed
      simp [failed] at run
    rw [if_pos pass] at run
    have noPrime (i : ℕ) (hi : i < g) : ¬ (base + 1 + i).Prime := by
      intro hp
      have hit := (correct i (by omega)).mpr hp
      rw [testBit_before_gap hi] at hit
      contradiction
    have primeFound : prime.Prime := by
      have hp := (correct g (by omega)).mp (testBit_first_gap n packed)
      simpa only [prime, Nat.add_assoc, Nat.add_comm g 1] using hp
    have checked := extend_prime (extend_composites prev noPrime) primeFound pass
    have tailBits (i : ℕ) (hi : i < k - (g + 1)) :
        (gapMask n (packed / 512)).testBit i = true ↔ (prime + 1 + i).Prime := by
      rw [← testBit_tail_gap]
      have atIndex : base + 1 + (g + 1 + i) = prime + 1 + i := by dsimp [prime]; omega
      simpa only [atIndex] using correct (g + 1 + i) (by omega)
    have extended := ih checked (by omega) tailBits run
    rw [show prime + (k - (g + 1)) = base + k by dsimp [prime]; omega] at extended
    exact extended

/-- Extend a checked prime prefix by validating the packed gaps against a
slice of the certified composite mask and testing only the prime sums. -/
theorem extend_gap_segment
    {ok : ℕ → Bool} {r a bigWidth offset k macroMask n packed start result : ℕ}
    {bigRows : List (ℕ × ℕ)}
    (table : bigRows = rowTable bigWidth (primesThrough r))
    (lo : r ≤ a) (positive : 0 < a) (top : a + 1 + bigWidth ≤ (r + 1) ^ 2)
    (macroBits : macroMask = lowBits (compositeMask (a + 1) bigRows) bigWidth)
    (fits : offset + k ≤ bigWidth) (prev : Checked ok (a + offset) start)
    (mask_eq : gapMask n packed = gapPrimeSlice macroMask offset k)
    (span : gapSpan n packed ≤ k)
    (run : gapScan ok n packed (a + offset) start = some result) :
    Checked ok (a + offset + k) result := by
  apply gapScan_sound prev span _ run
  intro i hi
  rw [mask_eq]
  simpa [gapPrimeSlice, Nat.shiftLeft_eq, hi] using
    mask_segment_prime_iff table lo positive top macroBits fits hi

end OMA.S_mo_212985.BitSieve

#print axioms OMA.S_mo_212985.BitSieve.extend_gap_segment
#print axioms OMA.S_mo_212985.BitSieve.gapSpan_le_of_mask
