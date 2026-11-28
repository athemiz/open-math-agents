import SegmentosDaMascara

namespace OMA.S_mo_212985.BitSieve

open Progress

/-- Invert the composite mask within the block. Bits above the block are ignored. -/
private def primeBits (mask width : ℕ) : ℕ :=
  ((2^width - 1) ^^^ mask) % 2^width

/-- Search the highest power of two below the mask by halving the index interval. -/
private def topSearch (bits : ℕ) : (fuel low high : ℕ) → ℕ
  | 0, low, _ => low
  | fuel+1, low, high =>
    if high ≤ low+1 then low else
      let middle := (low+high)/2
      if 2^middle ≤ bits then topSearch bits fuel middle high
      else topSearch bits fuel low middle

private def backward (top : ℕ → ℕ → ℕ) (allowed : ℕ → Bool) (base : ℕ) :
    (fuel limit bits current : ℕ) → Option ℕ
  | 0, _, bits, current => if bits = 0 then some current else none
  | fuel+1, limit, bits, current =>
    if bits = 0 then some current else
      let i := top bits limit
      let p := base+1+i
      if allowed current && decide (p ≤ current) then
        backward top allowed base fuel i (bits-2^i) (current-p)
      else none

/-- Traverse prime positions in decreasing order and recover the initial sum. -/
def scanBinary (mask : ℕ) (allowed : ℕ → Bool) (base width finish : ℕ) : Option ℕ :=
  backward (fun bits limit => topSearch bits limit 0 limit)
    allowed base width width (primeBits mask width) finish

private theorem testBit_primeBits {mask width i : ℕ} (hi : i < width) :
    (primeBits mask width).testBit i = !mask.testBit i := by
  simp [primeBits, hi]

private theorem log2_of_ends {bits low high : ℕ}
    (hlo : 2^low ≤ bits) (hhi : bits < 2^high) (gap : high ≤ low+1) :
    low = bits.log2 := by
  have hn : bits ≠ 0 := (Nat.pos_of_ne_zero (pow_ne_zero low (by decide : (2 : ℕ) ≠ 0))).trans_le hlo |>.ne'
  exact ((Nat.log2_eq_iff hn).2 ⟨hlo,
    hhi.trans_le (Nat.pow_le_pow_of_le (by decide) gap)⟩).symm

private theorem topSearch_eq_log2 {bits fuel low high : ℕ}
    (gap : high ≤ low+fuel+1) (hlo : 2^low ≤ bits) (hhi : bits < 2^high) :
    topSearch bits fuel low high = bits.log2 := by
  induction fuel generalizing low high with
  | zero =>
    change low = bits.log2
    exact log2_of_ends hlo hhi (by omega)
  | succ fuel ih =>
    simp only [topSearch]
    split
    next bounded => exact log2_of_ends hlo hhi bounded
    next wide =>
      let m := (low+high)/2
      change (if 2^m ≤ bits then topSearch bits fuel m high else topSearch bits fuel low m) = _
      have mid_at_left : low < m := by dsimp [m]; omega
      have mid_at_right : m < high := by dsimp [m]; omega
      by_cases hm : 2^m ≤ bits
      · rw [if_pos hm]
        exact ih (by omega) hm hhi
      · rw [if_neg hm]
        exact ih (by omega) hlo (lt_of_not_ge hm)

private theorem clear_top_eq_mod {bits : ℕ} (hn : bits ≠ 0) :
    bits - 2^bits.log2 = bits % 2^bits.log2 := by
  have upper := Nat.lt_log2_self (n := bits)
  rw [pow_succ] at upper
  rw [Nat.mod_eq_sub_mod (Nat.log2_self_le hn), Nat.mod_eq_of_lt (by omega)]

private theorem primes_step (n : ℕ) :
    Progress.primes ((n+1 : ℕ) : ℤ) = Progress.primes (n : ℤ) +
      (if (n+1).Prime then ((n+1 : ℕ) : ℤ) else 0) := by
  by_cases hzero : n = 0
  · subst n
    decide
  have interval :
      Finset.Icc (2 : ℤ) ((n : ℤ)+1) =
        insert ((n : ℤ)+1) (Finset.Icc 2 (n : ℤ)) := by
    ext z
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have fresh : ((n : ℤ)+1) ∉
      (Finset.Icc 2 (n : ℤ)).filter (fun z => z.toNat.Prime) := by
    simp
  have cast : ((n : ℤ)+1).toNat = n+1 := by omega
  simp only [Nat.cast_add, Nat.cast_one, Progress.primes, interval, Finset.filter_insert, cast]
  by_cases hp : (n+1).Prime <;> simp [hp, Finset.sum_insert fresh, add_comm]

private theorem primes_flat {base low high : ℕ}
    (order : low ≤ high) (none : ∀ j, low ≤ j → j < high → ¬ (base+1+j).Prime) :
    Progress.primes ((base+high : ℕ) : ℤ) = Progress.primes ((base+low : ℕ) : ℤ) := by
  induction high with
  | zero =>
    have low_zero : low = 0 := by omega
    rw [low_zero]
  | succ high ih =>
    by_cases same : low = high+1
    · simp [same]
    · have hlt : low ≤ high := by omega
      have np : ¬ (base+high+1).Prime := by
        rw [show base+high+1 = base+1+high by omega]
        exact none high hlt (by omega)
      rw [show base+high.succ = (base+high)+1 by omega, primes_step, if_neg np, add_zero]
      exact ih hlt (fun j left right => none j left (by omega))

private theorem backward_empty_sound {base width start current : ℕ}
    {allowed : ℕ → Bool}
    (correct : ∀ j < width, (0 : ℕ).testBit j = true ↔ (base+1+j).Prime)
    (initial : (start : ℤ) = Progress.primes (base : ℤ))
    (start_ok : allowed start = true) (equal : current = start) :
    (current : ℤ) = Progress.primes ((base+width : ℕ) : ℤ) ∧
      ∀ j ≤ width, allowed (Progress.primes ((base+j : ℕ) : ℤ)).toNat = true := by
  have empty {j : ℕ} (hi : j ≤ width) :
      Progress.primes ((base+j : ℕ) : ℤ) = Progress.primes (base : ℤ) := by
    simpa only [Nat.add_zero] using primes_flat (base := base) (low := 0) (high := j)
      (Nat.zero_le j) (fun k _ hk hp => by
        have bit := (correct k (hk.trans_le hi)).mpr hp
        simp at bit)
  refine ⟨by rw [equal, initial, empty le_rfl], ?_⟩
  intro j hj
  rwa [empty hj, ← initial, Int.toNat_natCast]

private theorem backward_sound {top : ℕ → ℕ → ℕ} {allowed : ℕ → Bool}
    (top_ok : ∀ n w, n ≠ 0 → n < 2^w → top n w = n.log2)
    {base start : ℕ} (initial : (start : ℤ) = Progress.primes (base : ℤ))
    (start_ok : allowed start = true) {fuel width bits current : ℕ}
    (enough : width ≤ fuel) (bound : bits < 2^width)
    (correct : ∀ j < width, bits.testBit j = true ↔ (base+1+j).Prime)
    (run : backward top allowed base fuel width bits current = some start) :
    (current : ℤ) = Progress.primes ((base+width : ℕ) : ℤ) ∧
      ∀ j ≤ width, allowed (Progress.primes ((base+j : ℕ) : ℤ)).toNat = true := by
  induction fuel generalizing width bits current with
  | zero =>
    have wz : width = 0 := by omega
    subst width
    have bz : bits = 0 := by simpa using bound
    subst bits
    exact backward_empty_sound correct initial start_ok (by simpa [backward] using run)
  | succ fuel ih =>
    by_cases hn : bits = 0
    · subst bits
      exact backward_empty_sound correct initial start_ok (by simpa [backward] using run)
    have top_eq := top_ok bits width hn bound
    let i := bits.log2
    let p := base+1+i
    have hi : i < width := (Nat.log2_lt hn).2 bound
    have p_prime : p.Prime := (correct i hi).mp (Nat.testBit_log2 hn)
    simp only [backward, if_neg hn, top_eq] at run
    change (if allowed current && decide (p ≤ current) then
      backward top allowed base fuel i (bits-2^i) (current-p) else none) = some start at run
    have check : (allowed current && decide (p ≤ current)) = true := by
      by_contra failed
      simp [failed] at run
    obtain ⟨allowed_current, p_le⟩ := by
      simpa only [Bool.and_eq_true, decide_eq_true_eq] using check
    have step : backward top allowed base fuel i (bits-2^i) (current-p) = some start := by
      simpa only [check, if_true] using run
    have bound_step : bits-2^i < 2^i := by
      rw [clear_top_eq_mod hn]
      exact Nat.mod_lt _ (by positivity)
    have correct_step (j : ℕ) (hj : j < i) :
        (bits-2^i).testBit j = true ↔ (base+1+j).Prime := by
      rw [clear_top_eq_mod hn, Nat.testBit_mod_two_pow]
      simpa [show j < bits.log2 from hj] using correct j (hj.trans hi)
    obtain ⟨last, earlier⟩ := ih (by omega) bound_step correct_step step
    have p_sum : (current : ℤ) = Progress.primes ((base+(i+1) : ℕ) : ℤ) := by
      rw [show base+(i+1) = (base+i)+1 by omega, primes_step,
        show base+i+1 = p by dsimp [p]; omega, if_pos p_prime, ← last]
      exact_mod_cast (Nat.sub_add_cancel p_le).symm
    have plateau (j : ℕ) (lower : i+1 ≤ j) (upper : j ≤ width) :
        Progress.primes ((base+j : ℕ) : ℤ) = Progress.primes ((base+(i+1) : ℕ) : ℤ) := by
      apply primes_flat lower
      intro k hk kj prime
      have off : bits.testBit k = false := Nat.testBit_lt_two_pow
        (Nat.lt_log2_self.trans_le (Nat.pow_le_pow_of_le (by decide) hk))
      have on := (correct k (kj.trans_le upper)).mpr prime
      simp [off] at on
    refine ⟨p_sum.trans (plateau width (by omega) le_rfl).symm, ?_⟩
    intro j hj
    by_cases low : j ≤ i
    · exact earlier j low
    · rwa [plateau j (by omega) hj, ← p_sum, Int.toNat_natCast]

private theorem scanBinary_sound {mask base width start finish : ℕ} {allowed : ℕ → Bool}
    (correct : ∀ i < width, mask.testBit i = false ↔ (base+1+i).Prime)
    (initial : (start : ℤ) = Progress.primes (base : ℤ)) (start_ok : allowed start = true)
    (run : scanBinary mask allowed base width finish = some start) :
    (finish : ℤ) = Progress.primes ((base+width : ℕ) : ℤ) ∧
      ∀ j ≤ width, allowed (Progress.primes ((base+j : ℕ) : ℤ)).toNat = true := by
  apply backward_sound (fun _ _ _ hb => topSearch_eq_log2 (by omega) (by omega) hb)
    initial start_ok le_rfl (Nat.mod_lt _ (by positivity)) _ run
  intro i hi
  change (primeBits mask width).testBit i = true ↔ (base+1+i).Prime
  rw [testBit_primeBits hi]
  simpa using correct i hi

/-- Extend a checked prime prefix using a slice of a certified composite mask. -/
theorem extend_binary_segment
    {ok : ℕ → Bool} {r a bigWidth offset k macroMask subMask start result : ℕ}
    {bigRows : List (ℕ × ℕ)}
    (table : bigRows = rowTable bigWidth (primesThrough r))
    (lo : r ≤ a) (positive : 0 < a) (top : a + 1 + bigWidth ≤ (r + 1) ^ 2)
    (macroBits : macroMask = lowBits (compositeMask (a + 1) bigRows) bigWidth)
    (fits : offset + k ≤ bigWidth)
    (prev : Checked ok (a + offset) start)
    (subBits : subMask = lowBits (macroMask >>> offset) k)
    (run : scanBinary subMask ok (a + offset) k result = some start) :
    Checked ok (a + offset + k) result := by
  have correct (i : ℕ) (hi : i < k) :
      subMask.testBit i = false ↔ (a + offset + 1 + i).Prime := by
    rw [subBits]
    exact mask_segment_prime_iff table lo positive top macroBits fits hi
  have startOK := prev.2 (a + offset) le_rfl
  rw [← prev.1, Int.toNat_natCast] at startOK
  obtain ⟨last, inside⟩ := scanBinary_sound correct prev.1 startOK run
  refine ⟨last, fun n hn => ?_⟩
  rcases le_total n (a + offset) with h | h
  · exact prev.2 n h
  · simpa [Nat.add_sub_of_le h] using inside (n - (a + offset)) (by omega)

end OMA.S_mo_212985.BitSieve
