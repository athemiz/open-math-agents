import DadosPequenosDoQuarto
import FourthTinyPrefix
import FourthSmallBand001
import SegmentosDaMascara

namespace OMA.S_mo_212985.FourthRough.FastPages

open BitSieve RoughRecursion

def lane (packed i : ℕ) : ℕ := (packed >>> (32*i)) % 4294967296

def atOffset (packed next i : ℕ) : ℕ := if i < 128 then lane packed i else next

def checkPage (base mask packed next : ℕ) : Bool :=
  (List.range 128).all fun i =>
    decide (atOffset packed next (i+1) =
      lane packed i + if mask.testBit i then 0 else base+i+1)

theorem prefix_step (n : ℕ) :
    primePrefix (n+1) = primePrefix n + if (n+1).Prime then n+1 else 0 := by
  unfold primePrefix
  rw [Nat.primesLE_succ]
  split
  next hp =>
    have fresh : n+1 ∉ n.primesLE := by simp [Nat.mem_primesLE]
    rw [Finset.sum_insert fresh]
    omega
  next hn => simp

theorem check_sound {base mask packed next : ℕ}
    (tested : checkPage base mask packed next = true)
    (primality : ∀ i < 128, mask.testBit i = false ↔ (base+i+1).Prime)
    (first : lane packed 0 = primePrefix base) :
    ∀ i ≤ 128, atOffset packed next i = primePrefix (base+i) := by
  intro i
  induction i with
  | zero =>
    intro _
    simpa [atOffset] using first
  | succ i ih =>
    intro hi
    have hlt : i < 128 := by omega
    have prev : lane packed i = primePrefix (base+i) := by
      simpa [atOffset, hlt] using ih (by omega)
    have step := of_decide_eq_true (List.all_eq_true.mp tested i (List.mem_range.mpr hlt))
    change atOffset packed next (i+1) =
      lane packed i + (if mask.testBit i then 0 else base+i+1) at step
    rw [step, prev, ← Nat.add_assoc, prefix_step]
    cases bit : mask.testBit i with
    | false => simp [(primality i hlt).mp bit]
    | true =>
      have composite : ¬ (base+i+1).Prime := by
        intro prime
        simpa [bit] using (primality i hlt).mpr prime
      simp [composite]

def allBits : ℕ :=
  lowBits FourthTinyPrefix.composite 1103 |||
    ((lowBits FourthSmallBand001.mask (36864-1103)) <<< 1103)

theorem allBits_ok {i : ℕ} (hi : i < 36864) :
    allBits.testBit i = false ↔ (i+1).Prime := by
  by_cases lo : i < 1103
  · have prime := FourthTinyPrefix.smallMask_ok (i := i+1) (by omega)
    have ones : (((1 : ℕ) <<< 1103) - 1).testBit i = true := by
      simpa only [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one,
        decide_eq_true_eq] using lo
    have tiny : (lowBits FourthTinyPrefix.composite 1103).testBit i =
        FourthTinyPrefix.composite.testBit i := by
      simpa only [Nat.shiftRight_zero, Nat.zero_add] using
        (testBit_lowBits_shiftRight (mask := FourthTinyPrefix.composite) (offset := 0) lo)
    rw [allBits, Nat.testBit_or, Nat.testBit_shiftLeft, tiny]
    simp only [show ¬ i ≥ 1103 by omega, decide_false, Bool.false_and, Bool.or_false,
      FourthTinyPrefix.composite, Nat.testBit_xor, ones, Nat.testBit_shiftRight, Bool.true_xor]
    simpa [Nat.add_comm 1 i] using prime
  · have above : 1103 ≤ i := by omega
    have under : i - 1103 < 36864-1103 := by omega
    have prime := mask_segment_prime_iff
      (r := 1103) (a := 1103) (bigWidth := 262144)
      (offset := 0) (k := 36864-1103) (i := i-1103)
      (macroMask := FourthSmallBand001.mask)
      (BitSieve.Certified.FourthCubeRows.rows_ok 262144)
      (by decide) (by decide) (by decide) FourthSmallBand001.mask_ok (by decide) under
    have unshifted : (lowBits FourthSmallBand001.mask (36864-1103)).testBit (i-1103) = false ↔
        (i+1).Prime := by
      simpa only [Nat.shiftRight_zero, Nat.add_zero, show 1103+1+(i-1103)=i+1 by omega] using prime
    have tiny : (lowBits FourthTinyPrefix.composite 1103).testBit i = false := by
      simp [lowBits, Nat.shiftLeft_eq, lo]
    rw [allBits, Nat.testBit_or, tiny, Bool.false_or, Nat.testBit_shiftLeft]
    simpa only [above, decide_true, Bool.true_and] using unshifted

theorem slice_ok {master mask j : ℕ} (master_eq : master = allBits)
    (slice_eq : mask = lowBits (master >>> (j*128)) 128) (bound : j < 288) :
    ∀ i < 128, mask.testBit i = false ↔ (j*128+i+1).Prime := by
  intro i hi
  rw [slice_eq, testBit_lowBits_shiftRight hi, master_eq]
  exact allBits_ok (by omega)

structure PageProof (j anchor next : ℕ) : Prop where
  values : ∀ i < 128, primePrefix (j*128) = anchor → read (j*128+i) = primePrefix (j*128+i)
  finish : primePrefix (j*128) = anchor → primePrefix ((j+1)*128) = next

theorem certify {j anchor next mask packed : ℕ}
    (route : page j = packed) (first : lane packed 0 = anchor)
    (tested : checkPage (j*128) mask packed next = true)
    (primality : ∀ i < 128, mask.testBit i = false ↔ (j*128+i+1).Prime) :
    PageProof j anchor next := by
  constructor
  · intro i hi atStart
    have quotient : (j*128+i)/128 = j := by omega
    have remainder : (j*128+i)%128 = i := by omega
    rw [read, quotient, remainder, route]
    simpa [atOffset, hi, lane] using check_sound tested primality (first.trans atStart.symm) i hi.le
  · intro atStart
    have result := check_sound tested primality (first.trans atStart.symm) 128 le_rfl
    simpa [atOffset, Nat.add_mul] using result.symm

theorem at_zero : primePrefix 0 = 0 := by
  simp [primePrefix]

structure SpanProof (lo count anchor next : ℕ) : Prop where
  values : ∀ j, lo ≤ j → j < lo+count → ∀ i < 128,
    primePrefix (lo*128) = anchor → read (j*128+i) = primePrefix (j*128+i)
  finish : primePrefix (lo*128) = anchor → primePrefix ((lo+count)*128) = next

theorem one {j anchor next : ℕ} (verified : PageProof j anchor next) :
    SpanProof j 1 anchor next := by
  constructor
  · intro u lo hi i hi' atStart
    have same : u = j := by omega
    subst u
    exact verified.values i hi' atStart
  · exact verified.finish

theorem append {lo first second anchor mid next : ℕ}
    (left : SpanProof lo first anchor mid) (right : SpanProof (lo+first) second mid next) :
    SpanProof lo (first+second) anchor next := by
  constructor
  · intro j jlo jhi i hi atStart
    by_cases h : j < lo+first
    · exact left.values j jlo h i hi atStart
    · exact right.values j (by omega) (by omega) i hi (left.finish atStart)
  · intro atStart
    rw [← Nat.add_assoc]
    exact right.finish (left.finish atStart)

theorem span_sound {count next : ℕ} (verified : SpanProof 0 count 0 next)
    {x : ℕ} (bound : x < count*128) : read x = primePrefix x := by
  have quotient : x/128 < count := by omega
  have remainder : x%128 < 128 := by omega
  have result := verified.values (x/128) (Nat.zero_le _) (by simpa using quotient)
    (x%128) remainder at_zero
  simpa only [Nat.div_add_mod'] using result

#print axioms certify

end OMA.S_mo_212985.FourthRough.FastPages
