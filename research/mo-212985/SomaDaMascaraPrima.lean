import SegmentosDaMascara

namespace OMA.S_mo_212985.BitSieve

open Progress

private def pack (width lanes : ℕ) (digit : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.range lanes, digit i * 2 ^ (width * i)

private theorem pack_succ (width n : ℕ) (f : ℕ → ℕ) :
    pack width (n + 1) f = 2 ^ (width * n) * f n + pack width n f := by
  simp [pack, Finset.sum_range_succ, Nat.mul_comm, Nat.add_comm]

private theorem pack_lt {width n : ℕ} {f : ℕ → ℕ}
    (bounded : ∀ i < n, f i < 2 ^ width) : pack width n f < 2 ^ (width * n) := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    have previous := ih fun i hi => bounded i (by omega)
    have last := bounded n (by omega)
    rw [pack_succ, Nat.mul_succ, pow_add]
    calc
      _ < 2 ^ (width * n) * f n + 2 ^ (width * n) := Nat.add_lt_add_left previous _
      _ = 2 ^ (width * n) * (f n + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ last

private theorem pack_bit {w n : ℕ} {f : ℕ → ℕ}
    (bounded : ∀ i < n, f i < 2 ^ w) {i j : ℕ} (hi : i < n) (hj : j < w) :
    (pack w n f).testBit (w * i + j) = (f i).testBit j := by
  induction n with
  | zero => omega
  | succ n ih =>
    have previous : ∀ k < n, f k < 2 ^ w := fun k hk => bounded k (by omega)
    rw [pack_succ, Nat.testBit_two_pow_mul_add _ (pack_lt previous)]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with earlier | rfl
    · have cap : w * i + j < w * n := calc
        _ < w * (i + 1) := by rw [Nat.mul_succ]; omega
        _ ≤ _ := Nat.mul_le_mul_left w earlier
      rw [if_pos cap, ih previous earlier]
    · simp

private theorem pack_congr (w n : ℕ) {f g : ℕ → ℕ}
    (same : ∀ i < n, f i = g i) : pack w n f = pack w n g := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [same _ (Finset.mem_range.mp hi)]

private theorem pack_add (w n : ℕ) (f g : ℕ → ℕ) :
    pack w n (fun i => f i + g i) = pack w n f + pack w n g := by
  simp [pack, add_mul, Finset.sum_add_distrib]

private theorem pack_mul (w n c : ℕ) (f : ℕ → ℕ) :
    pack w n (fun i => c * f i) = c * pack w n f := by
  simp [pack, Finset.mul_sum, mul_assoc]

/-- In each lane of `2*w` bits, select the lower `w` bits. -/
def lowerLanes (w n : ℕ) : ℕ := ((1 <<< w) - 1) * multipleMask (2*w) n

private theorem lowerLanes_eq_pack {w : ℕ} (hw : 0 < w) (n : ℕ) :
    lowerLanes w n = pack (2*w) n (fun _ => 2^w - 1) := by
  have hp : 1 < (2 : ℕ) ^ (2*w) := Nat.one_lt_two_pow (by omega)
  simp only [lowerLanes, multipleMask, Nat.shiftLeft_eq, one_mul]
  rw [pow_mul, ← Nat.geomSum_eq hp, Finset.mul_sum]
  simp [pack, pow_mul]

private theorem select_pack {w n e : ℕ} {f : ℕ → ℕ}
    (hw : 0 < w) (he : e < 2) (bounded : ∀ i < 2*n, f i < 2^w) :
    ((pack w (2*n) f >>> (w*e)) &&& lowerLanes w n) =
      pack (2*w) n (fun i => f (2*i+e)) := by
  have fw {i : ℕ} (hi : i < n) : f (2*i+e) < 2^(2*w) :=
    (bounded _ (by omega)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have mw : 2^w - 1 < (2 : ℕ)^(2*w) := by
    exact (Nat.sub_lt (Nat.two_pow_pos _) (by decide)).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
  rw [lowerLanes_eq_pack hw]
  apply Nat.eq_of_testBit_eq
  intro v
  let i := v / (2*w)
  let j := v % (2*w)
  have hj : j < 2*w := Nat.mod_lt _ (by omega)
  have hv : v = 2*w*i+j := by
    simpa only [i, j, Nat.add_comm] using (Nat.mod_add_div v (2*w)).symm
  rw [Nat.testBit_and, Nat.testBit_shiftRight]
  rw [hv]
  by_cases hi : i < n
  · rw [pack_bit (fun _ _ => mw) hi hj, pack_bit (fun _ h => fw h) hi hj]
    rw [Nat.testBit_two_pow_sub_one]
    by_cases half : j < w
    · simp only [half, decide_true, Bool.and_true]
      have shifted : w * e + (2*w*i+j) = w*(2*i+e)+j := by ring
      rw [shifted, pack_bit bounded (by omega) half]
    · have fSmall : f (2*i+e) < 2^j :=
        (bounded _ (by omega)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      simp [half, Nat.testBit_lt_two_pow fSmall]
  · have ge : (2*w)*n ≤ (2*w)*i+j :=
      (Nat.mul_le_mul_left _ (by omega : n ≤ i)).trans (Nat.le_add_right _ _)
    have zero {g : ℕ → ℕ} (hg : ∀ i < n, g i < 2^(2*w)) :
        (pack (2*w) n g).testBit ((2*w)*i+j) = false :=
      Nat.testBit_lt_two_pow ((pack_lt hg).trans_le (Nat.pow_le_pow_right (by decide) ge))
    rw [zero (fun _ _ => mw), zero (fun _ h => fw h), Bool.and_false]

private def bitCount (bits width start : ℕ) : ℕ :=
  ∑ j ∈ Finset.range width, (bits.testBit (start+j)).toNat

private def bitWeight (bits width start : ℕ) : ℕ :=
  ∑ j ∈ Finset.range width, j * (bits.testBit (start+j)).toNat

private theorem self_lt_two_pow (w : ℕ) : w < 2^w := by
  induction w with
  | zero => decide
  | succ w ih => rw [pow_succ]; omega

private theorem bitCount_lt (bits w a : ℕ) : bitCount bits w a < 2^w := by
  unfold bitCount
  have hc : (∑ j ∈ Finset.range w, (bits.testBit (a+j)).toNat) ≤
      ∑ _j ∈ Finset.range w, (1 : ℕ) := by
    apply Finset.sum_le_sum
    intro j _
    cases bits.testBit (a+j) <;> decide
  exact (by simpa using hc : _ ≤ w).trans_lt (self_lt_two_pow w)

private theorem bitWeight_lt (bits w a : ℕ) : bitWeight bits w a < 2^w := by
  unfold bitWeight
  have hc : (∑ j ∈ Finset.range w, j * (bits.testBit (a+j)).toNat) ≤
      ∑ j ∈ Finset.range w, j := by
    apply Finset.sum_le_sum
    intro j _
    cases bits.testBit (a+j) <;> simp
  have bound (n : ℕ) : (∑ j ∈ Finset.range n, j) < 2^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have h := self_lt_two_pow n
      omega
  exact hc.trans_lt (bound w)

private theorem bitCount_split (bits w a : ℕ) :
    bitCount bits (w+w) a = bitCount bits w a + bitCount bits w (a+w) := by
  simp [bitCount, Finset.sum_range_add, Nat.add_comm, Nat.add_left_comm]

private theorem bitWeight_split (bits w a : ℕ) :
    bitWeight bits (w+w) a = bitWeight bits w a + bitWeight bits w (a+w) +
      w * bitCount bits w (a+w) := by
  unfold bitWeight bitCount
  rw [Finset.sum_range_add]
  have split : (∑ j ∈ Finset.range w, (w+j) * (bits.testBit (a+(w+j))).toNat) =
      w * (∑ j ∈ Finset.range w, (bits.testBit (a+w+j)).toNat) +
      ∑ j ∈ Finset.range w, j * (bits.testBit (a+w+j)).toNat := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [add_mul, show a+(w+j)=a+w+j by omega]
  rw [split]
  omega

private def combineLanes (w n counts weights : ℕ) : ℕ × ℕ :=
  let mask := lowerLanes w n
  let highCount := (counts >>> w) &&& mask
  ((counts &&& mask) + highCount,
    ((weights &&& mask) + ((weights >>> w) &&& mask)) + w * highCount)

private def maskStats (bits n : ℕ) : ℕ → ℕ × ℕ
  | 0 => (bits, 0)
  | d+1 =>
    match maskStats bits (2*n) d with
    | (counts, weights) => combineLanes (1 <<< d) n counts weights

private theorem combineLanes_eq (bits w n : ℕ) (hw : 0 < w) :
    combineLanes w n
      (pack w (2*n) (fun i => bitCount bits w (w*i)))
      (pack w (2*n) (fun i => bitWeight bits w (w*i))) =
    (pack (w+w) n (fun i => bitCount bits (w+w) ((w+w)*i)),
      pack (w+w) n (fun i => bitWeight bits (w+w) ((w+w)*i))) := by
  let c := fun i => bitCount bits w (w*i)
  let s := fun i => bitWeight bits w (w*i)
  have cb : ∀ i < 2*n, c i < 2^w := fun _ _ => bitCount_lt ..
  have sb : ∀ i < 2*n, s i < 2^w := fun _ _ => bitWeight_lt ..
  have ce := select_pack (e := 0) hw (by decide) cb
  have co := select_pack (e := 1) hw (by decide) cb
  have se := select_pack (e := 0) hw (by decide) sb
  have so := select_pack (e := 1) hw (by decide) sb
  simp only [mul_zero, mul_one, add_zero, Nat.shiftRight_zero] at ce co se so
  change combineLanes w n (pack w (2*n) c) (pack w (2*n) s) = _
  simp only [combineLanes, ce, co, se, so, ← pack_mul, ← pack_add]
  rw [show 2*w = w+w by omega]
  apply Prod.ext
  · apply pack_congr
    intro i _
    dsimp [c]
    rw [bitCount_split, show w * (2*i) = (w+w)*i by ring,
      show w * (2*i+1) = (w+w)*i+w by ring]
  · apply pack_congr
    intro i _
    dsimp [c, s]
    rw [bitWeight_split, show w * (2*i) = (w+w)*i by ring,
      show w * (2*i+1) = (w+w)*i+w by ring]

private theorem maskStats_eq {bits n d : ℕ} (bounded : bits < 2 ^ ((2^d)*n)) :
    maskStats bits n d =
      (pack (2^d) n (fun i => bitCount bits (2^d) ((2^d)*i)),
        pack (2^d) n (fun i => bitWeight bits (2^d) ((2^d)*i))) := by
  induction d generalizing n with
  | zero =>
    have bb : bits < 2^n := by simpa using bounded
    simp only [maskStats, pow_zero, one_mul]
    apply Prod.ext
    · apply Nat.eq_of_testBit_eq
      intro i
      have hb : ∀ j < n, bitCount bits 1 j < 2^1 := fun j _ => bitCount_lt bits 1 j
      by_cases hi : i < n
      · have eq := pack_bit hb hi (show 0 < (1 : ℕ) by decide)
        simp only [one_mul, add_zero] at eq
        rw [eq]
        cases hi' : bits.testBit i <;> simp [bitCount, hi']
      · have ge : n ≤ i := by omega
        have pp := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ge
        rw [Nat.testBit_lt_two_pow (bb.trans_le pp),
          Nat.testBit_lt_two_pow ((by simpa using pack_lt hb : _ < 2^n).trans_le pp)]
    · simp [pack, bitWeight]
  | succ d ih =>
    have scale : 2^d*(2*n) = 2^(d+1)*n := by rw [pow_succ]; ring
    rw [maskStats, ih (n := 2*n) (by rwa [scale])]
    simpa only [Nat.shiftLeft_eq, one_mul, pow_succ, mul_two] using
      combineLanes_eq bits (2^d) n (Nat.two_pow_pos _)

/-- Sum prime positions `base+1` through `base+width`. Outside `width`, the input
mask is ignored. Supply a lane depth with `width ≤ 2^depth`. -/
def primeMaskWeight (base width depth composite : ℕ) : ℕ :=
  let bits := lowBits (((1 <<< width)-1) ^^^ composite) width
  let (count, weight) := maskStats bits 1 depth
  (base+1)*count + weight

private theorem primeMaskWeight_eq_sum {base width depth composite : ℕ}
    (size : width ≤ 2^depth)
    (correct : ∀ i < width, composite.testBit i = false ↔ (base+1+i).Prime) :
    primeMaskWeight base width depth composite =
      ∑ i ∈ Finset.range width, if (base+1+i).Prime then base+1+i else 0 := by
  let bits := lowBits (((1 <<< width)-1) ^^^ composite) width
  have bound : bits < 2^width := by
    simpa [bits, lowBits, Nat.shiftLeft_eq] using
      (Nat.mod_lt (((1 <<< width)-1) ^^^ composite) (Nat.two_pow_pos width))
  have depthBound : bits < 2^((2^depth)*1) := by
    simpa only [mul_one] using bound.trans_le (Nat.pow_le_pow_right (by decide) size)
  have bit_spec (i : ℕ) : bits.testBit i = (decide (i < width) && !composite.testBit i) := by
    by_cases hi : i < width <;> simp [bits, lowBits, Nat.shiftLeft_eq, hi]
  change (let (c,w) := maskStats bits 1 depth; (base+1)*c+w) = _
  rw [maskStats_eq depthBound]
  simp only [pack, Finset.sum_range_one, mul_zero, pow_zero, mul_one, bitCount, bitWeight, zero_add]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  calc
    _ = ∑ i ∈ Finset.range (2^depth), (base+1+i) * (bits.testBit i).toNat := by
      simp only [add_mul]
    _ = ∑ i ∈ Finset.range width, (base+1+i) * (bits.testBit i).toNat := by
      symm
      apply Finset.sum_subset (Finset.range_mono size)
      intro i _ hi
      have h : ¬ i < width := fun hlo => hi (Finset.mem_range.mpr hlo)
      simp [bit_spec, h]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      have hw := Finset.mem_range.mp hi
      by_cases p : (base+1+i).Prime
      · simp [bit_spec, hw, (correct i hw).mpr p, p]
      · have hc : composite.testBit i = true := by
          cases hh : composite.testBit i with
          | false => exact (p ((correct i hw).mp hh)).elim
          | true => rfl
        simp [bit_spec, hw, hc, p]

private theorem primes_step (n : ℕ) :
    primes ((n+1 : ℕ) : ℤ) = primes (n : ℤ) +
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

private theorem primes_block (base width : ℕ) :
    primes ((base+width : ℕ) : ℤ) = primes (base : ℤ) +
      ((∑ i ∈ Finset.range width, if (base+1+i).Prime then base+1+i else 0 : ℕ) : ℤ) := by
  induction width with
  | zero => simp
  | succ w ih =>
    rw [show base+w.succ = (base+w)+1 by omega, primes_step, ih, Finset.sum_range_succ,
      Nat.cast_add, add_assoc]
    rw [show base+w+1 = base+1+w by omega]
    split <;> simp_all
    omega

/-- A certified composite mask gives the increase of the prime sum, with no checks
at intermediate cutoffs. -/
theorem aggregate_mask {base width depth composite delta : ℕ}
    (size : width ≤ 2^depth)
    (correct : ∀ i < width, composite.testBit i = false ↔ (base+1+i).Prime)
    (run : primeMaskWeight base width depth composite = delta) :
    primes ((base+width : ℕ) : ℤ) = primes (base : ℤ) + (delta : ℤ) := by
  rw [primes_block, ← primeMaskWeight_eq_sum size correct, run]

/-- Aggregate directly from certified sieve rows, taking only the first `k` bits. -/
theorem aggregate_block {r a width k depth delta : ℕ}
    {rows : List (ℕ × ℕ)} (table : rows = rowTable width (primesThrough r))
    (lo : r ≤ a) (positive : 0 < a) (top : a + 1 + width ≤ (r + 1)^2)
    (fits : k ≤ width) (size : k ≤ 2^depth)
    (run : primeMaskWeight a k depth (compositeMask (a+1) rows) = delta) :
    primes ((a+k : ℕ) : ℤ) = primes (a : ℤ) + (delta : ℤ) := by
  apply aggregate_mask size _ run
  intro i hi
  exact prime_iff_unmarked table (by omega) (by omega) top (hi.trans_le fits)

/-- Use the existing certified sieve rows to aggregate one slice of a composite mask. -/
theorem aggregate_segment {r a bigWidth offset k depth macroMask subMask delta : ℕ}
    {bigRows : List (ℕ × ℕ)}
    (table : bigRows = rowTable bigWidth (primesThrough r))
    (lo : r ≤ a) (positive : 0 < a) (top : a + 1 + bigWidth ≤ (r + 1)^2)
    (macroBits : macroMask = lowBits (compositeMask (a + 1) bigRows) bigWidth)
    (fits : offset+k ≤ bigWidth) (size : k ≤ 2^depth)
    (subBits : subMask = lowBits (macroMask >>> offset) k)
    (run : primeMaskWeight (a+offset) k depth subMask = delta) :
    primes ((a+offset+k : ℕ) : ℤ) = primes ((a+offset : ℕ) : ℤ) + (delta : ℤ) := by
  apply aggregate_mask size _ run
  intro i hi
  rw [subBits]
  exact mask_segment_prime_iff table lo positive top macroBits fits hi

end OMA.S_mo_212985.BitSieve

#print axioms OMA.S_mo_212985.BitSieve.aggregate_segment
#print axioms OMA.S_mo_212985.BitSieve.aggregate_block
