import JanelaPorBits

namespace OMA.S_mo_212985.BitSieve

theorem testBit_lowBits_shiftRight {mask offset k i : ℕ} (hi : i < k) :
    (lowBits (mask >>> offset) k).testBit i = mask.testBit (offset + i) := by
  simp [lowBits, Nat.shiftLeft_eq, hi]

/-- A slice of a truncated macro mask has the prime test of the corresponding interval. -/
theorem mask_segment_prime_iff {r a bigWidth offset k macroMask i : ℕ}
    {bigRows : List (ℕ × ℕ)}
    (table : bigRows = rowTable bigWidth (primesThrough r))
    (lo : r ≤ a) (positive : 0 < a) (top : a + 1 + bigWidth ≤ (r + 1) ^ 2)
    (macroBits : macroMask = lowBits (compositeMask (a + 1) bigRows) bigWidth)
    (fits : offset + k ≤ bigWidth) (hi : i < k) :
    (lowBits (macroMask >>> offset) k).testBit i = false ↔
      (a + offset + 1 + i).Prime := by
  have hwide : offset + i < bigWidth := by omega
  rw [testBit_lowBits_shiftRight hi, macroBits,
    show a + offset + 1 + i = (a + 1) + (offset + i) by omega]
  simpa [lowBits, Nat.shiftLeft_eq, hwide] using
    (prime_iff_unmarked (i := offset + i) table (by omega) (by omega) top hwide)

/-- Extend the checked prefix by scanning a numerical slice of the macro mask. -/
theorem extend_segment {ok : ℕ → Bool} {r a bigWidth offset k macroMask subMask start result : ℕ}
    {bigRows : List (ℕ × ℕ)}
    (table : bigRows = rowTable bigWidth (primesThrough r))
    (lo : r ≤ a) (positive : 0 < a) (top : a + 1 + bigWidth ≤ (r + 1) ^ 2)
    (macroBits : macroMask = lowBits (compositeMask (a + 1) bigRows) bigWidth)
    (fits : offset + k ≤ bigWidth)
    (prev : Checked ok (a + offset) start)
    (subBits : subMask = lowBits (macroMask >>> offset) k)
    (run : scan subMask ok (a + offset) k start = some result) :
    Checked ok (a + offset + k) result := by
  apply extend_mask prev _ run
  intro i hi
  rw [subBits]
  exact mask_segment_prime_iff table lo positive top macroBits fits hi

private def seedPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]

private theorem seedPrimes_ok : seedPrimes = primesThrough 64 := by decide +kernel

private def rapidPrime (n : ℕ) : Bool :=
  decide (2 ≤ n) && !(seedPrimes.any fun q => decide (q < n ∧ q ∣ n))

private theorem rapidPrime_ok {n : ℕ} (hn : n ≤ 4096) : rapidPrime n = true ↔ n.Prime := by
  constructor
  · intro h
    have hn2 : 2 ≤ n := by
      have checked := h
      simp [rapidPrime] at checked
      exact checked.1
    by_contra composite
    have hprime := Nat.minFac_prime (show n ≠ 1 by omega)
    have hlt := (Nat.not_prime_iff_minFac_lt hn2).mp composite
    have hsquare := Nat.minFac_sq_le_self (show 0 < n by omega) composite
    have h64 : n.minFac ≤ 64 := by
      by_contra! hlarge
      have hlarge_sq := Nat.pow_le_pow_left (show 65 ≤ n.minFac by omega) 2
      omega
    have hmem : n.minFac ∈ seedPrimes := by
      rw [seedPrimes_ok]
      exact mem_primesThrough.mpr ⟨hprime, h64⟩
    have hhit : (seedPrimes.any fun q => decide (q < n ∧ q ∣ n)) = true :=
      List.any_eq_true.mpr ⟨n.minFac, hmem, decide_eq_true ⟨hlt, Nat.minFac_dvd n⟩⟩
    rw [rapidPrime, hhit] at h
    simp at h
  · intro hp
    have hskip : (seedPrimes.any fun q => decide (q < n ∧ q ∣ n)) = false := by
      apply List.any_eq_false.mpr
      intro q hmem htest
      have hq := (mem_primesThrough.mp (seedPrimes_ok ▸ hmem)).1
      have ⟨hlt, hdvd⟩ := of_decide_eq_true htest
      rcases (Nat.dvd_prime hp).mp hdvd with heq | heq
      · have hq2 := hq.two_le
        omega
      · omega
    rw [rapidPrime, hskip]
    simp [hp.two_le]

/-- Compute the prime table using only the certified divisors through 64.
Use `rapidPrimesThrough_eq` with a bound on the requested endpoint. -/
def rapidPrimesThrough (r : ℕ) : List ℕ := (List.range (r + 1)).filter rapidPrime

theorem rapidPrimesThrough_eq {r : ℕ} (hr : r ≤ 4096) :
    rapidPrimesThrough r = primesThrough r := by
  unfold rapidPrimesThrough primesThrough
  apply List.filter_congr
  intro n hmem
  have hn : n ≤ 4096 := by
    have hlt := List.mem_range.mp hmem
    omega
  apply Bool.eq_iff_iff.mpr
  simp [rapidPrime_ok hn]

end OMA.S_mo_212985.BitSieve
