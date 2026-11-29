import IntervalosDeFatoresInferiores

namespace OMA.S_mo_212985.LowerFactors

open Progress BitSieve

structure State (anchor cut sum : ℕ) : Prop where
  known : primes (cut : ℤ) = sum
  clear : ∀ b : ℕ, anchor<b → b≤cut → ¬ b.Prime → ∀ t : ℕ, others (b : ℤ) ≠ total (t : ℤ)

private theorem flat {a w : ℕ} (noPrime : ∀ i<w, ¬(a+1+i).Prime) :
    primes ((a+w : ℕ) : ℤ) = primes (a : ℤ) := by
  rw [TerminalPrimePower.primes_eq_sum_primesLE, TerminalPrimePower.primes_eq_sum_primesLE]
  have xs : Nat.primesLE (a+w) = Nat.primesLE a := by
    ext p
    simp only [Nat.mem_primesLE]
    constructor
    · rintro ⟨hp, pp⟩
      refine ⟨?_,pp⟩
      by_contra! outside
      have eq : a+1+(p-a-1)=p := by omega
      exact noPrime (p-a-1) (by omega) (eq.symm ▸ pp)
    · rintro ⟨hp, pp⟩
      exact ⟨by omega,pp⟩
  rw [xs]

private theorem closedGap {anchor a w s h k : ℕ} (old : State anchor a s)
    (noPrime : ∀ i<w, ¬(a+1+i).Prime) (safe : band a w s h k = true) :
    State anchor (a+w) s := by
  refine ⟨(flat noPrime).trans old.known, ?_⟩
  intro b low high np t eq
  by_cases prior : b≤a
  · exact old.clear b low prior np t eq
  have idb : a+(b-a)=b := by omega
  have ps : primes (b : ℤ) = s := by
    have z := @flat a (b-a) (fun i (hi : i<b-a) => noPrime i (by omega))
    rw [idb] at z
    exact z.trans old.known
  have ab : 2*(s : ℤ) = (b : ℤ)*(b+1)-(t : ℤ)*(t+1) := by
    nlinarith only [partition b,twice_total b,twice_total t,ps,eq]
  have tb : t≤b := by
    by_contra! outside
    have positive := mul_pos (show (0:ℤ)<(t:ℤ)-b by omega) (show (0:ℤ)<(t:ℤ)+b+1 by omega)
    nlinarith only [ab,positive,Nat.cast_nonneg (α := ℤ) s]
  have factor : height b (b-t)=2*s := by
    unfold height
    rw [show 2*b+1-(b-t)=b+t+1 by omega]
    zify
    rw [Nat.cast_sub tb]
    nlinarith only [ab]
  exact band_sound safe (by omega) high (by omega) factor

private theorem primeStep {anchor a s : ℕ} (old : State anchor a s) (prime : (a+1).Prime) :
    State anchor (a+1) (s+(a+1)) := by
  refine ⟨?_,?_⟩
  · have fresh : a+1 ∉ Nat.primesLE a := by simp [Nat.mem_primesLE]
    have ps : primes ((a+1 : ℕ) : ℤ) = primes (a : ℤ)+((a+1 : ℕ) : ℤ) := by
      rw [TerminalPrimePower.primes_eq_sum_primesLE, TerminalPrimePower.primes_eq_sum_primesLE,
        Nat.primesLE_succ, if_pos prime, Finset.sum_insert fresh, add_comm]
    rw [ps,old.known]
    push_cast <;> rfl
  · intro b low high np t
    by_cases prior : b≤a
    · exact old.clear b low prior np t
    · exact False.elim (np ((by omega : b=a+1) ▸ prime))

/-- Each guide digit stores the first possible factor and the number to
test. A final guide digit also covers the tail past the last listed prime. -/
def scan : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, _, guide, a, w, s =>
    if band a w s ((guide%4294967296)/32) (guide%32) then some s else none
  | n+1, packed, guide, a, w, s =>
    let g := packed%512
    let p := a+g+1
    if band a g s ((guide%4294967296)/32) (guide%32) then
      scan n (packed/512) (guide/4294967296) p (w-(g+1)) (s+p)
    else none

private theorem bitsBefore {n packed i : ℕ} (lt : i<packed%512) :
    (gapMask (n+1) packed).testBit i=false := by simp [gapMask, not_le_of_gt lt]

private theorem bitsPrime (n packed : ℕ) :
    (gapMask (n+1) packed).testBit (packed%512)=true := by
  simp only [gapMask, Nat.testBit_shiftLeft, le_refl, decide_true, Nat.sub_self,
    Bool.true_and, Nat.testBit_zero, decide_eq_true_eq]
  omega

private theorem bitsTail (n packed i : ℕ) :
    (gapMask (n+1) packed).testBit (packed%512+1+i)=(gapMask n (packed/512)).testBit i := by
  have hle : packed%512 ≤ packed%512+1+i := by omega
  have hsub : packed%512+1+i-packed%512=i+1 := by omega
  have hdiv : (2*gapMask n (packed/512)+1)/2=gapMask n (packed/512) := by omega
  simp [gapMask, hle, hsub, Nat.testBit_add_one, hdiv]

private theorem scan_sound {n packed guide anchor a w s result : ℕ}
    (old : State anchor a s) (span : gapSpan n packed≤w)
    (bits : ∀ i<w, (gapMask n packed).testBit i=true ↔ (a+1+i).Prime)
    (run : scan n packed guide a w s=some result) : State anchor (a+w) result := by
  induction n generalizing packed guide a w s with
  | zero =>
    simp only [scan] at run
    split at run
    · rename_i safe
      have equal : s=result := Option.some.inj run
      subst result
      apply closedGap old _ safe
      intro i hi prime
      have hit := (bits i hi).mpr prime
      simp [gapMask] at hit
    · contradiction
  | succ n ih =>
    let g := packed%512
    let p := a+g+1
    change g+1+gapSpan n (packed/512)≤w at span
    simp only [scan] at run
    split at run
    · rename_i safe
      have noPrime (i : ℕ) (hi : i<g) : ¬(a+1+i).Prime := by
        intro prime
        have hit := (bits i (by omega)).mpr prime
        rw [bitsBefore hi] at hit
        contradiction
      have prime : p.Prime := by
        have hp := (bits g (by omega)).mp (bitsPrime n packed)
        simpa only [p, Nat.add_assoc, Nat.add_comm g 1] using hp
      have step := primeStep (closedGap old noPrime safe) prime
      have tail (i : ℕ) (hi : i<w-(g+1)) :
          (gapMask n (packed/512)).testBit i=true ↔ (p+1+i).Prime := by
        rw [← bitsTail]
        have idx : a+1+(g+1+i)=p+1+i := by dsimp [p]; omega
        simpa only [idx] using bits (g+1+i) (by omega)
      have rest := ih step (by omega) tail run
      rw [show p+(w-(g+1))=a+w by dsimp [p]; omega] at rest
      exact rest
    · contradiction

theorem extend {r a wide offset k mask n packed guide anchor s result : ℕ}
    {rows : List (ℕ × ℕ)}
    (table : rows=rowTable wide (primesThrough r))
    (lo : r≤a) (positive : 0<a) (top : a+1+wide≤(r+1)^2)
    (macroBits : mask=lowBits (compositeMask (a+1) rows) wide)
    (fits : offset+k≤wide) (old : State anchor (a+offset) s)
    (mask_eq : gapMask n packed=gapPrimeSlice mask offset k)
    (run : scan n packed guide (a+offset) k s=some result) :
    State anchor (a+offset+k) result := by
  apply scan_sound old (gapSpan_le_of_mask mask_eq) _ run
  intro i hi
  rw [mask_eq]
  simpa [gapPrimeSlice, Nat.shiftLeft_eq, hi] using
    mask_segment_prime_iff table lo positive top macroBits fits hi

#print axioms extend

end OMA.S_mo_212985.LowerFactors
