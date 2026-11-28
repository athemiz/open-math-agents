import BaseDaProva

namespace OMA.S_mo_212985.BitSieve

open Progress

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
  simp only [Nat.cast_add, Nat.cast_one, primes, interval, Finset.filter_insert, cast]
  by_cases hp : (n+1).Prime <;> simp [hp, Finset.sum_insert fresh, add_comm]

private def scanFrom (mask : ℕ) (allowed : ℕ → Bool) (base : ℕ) :
    (width index start : ℕ) → Option ℕ
  | 0, _, start => some start
  | width+1, index, start =>
    let composite := mask.testBit index
    let next := if composite then start else start + (base+1+index)
    if composite || allowed next then scanFrom mask allowed base width (index+1) next
    else none

/-- Scan `width` terms after `base`. A zero bit marks a prime. A failed test
on a new prime sum stops the scan. The starting value is supplied separately. -/
def scan (mask : ℕ) (allowed : ℕ → Bool) (base width start : ℕ) : Option ℕ :=
  scanFrom mask allowed base width 0 start

private theorem scanFrom_sound {mask base width index start result : ℕ}
    {allowed : ℕ → Bool}
    (correct : ∀ j < width, mask.testBit (index+j) = false ↔ (base+1+(index+j)).Prime)
    (initial : (start : ℤ) = primes ((base+index : ℕ) : ℤ))
    (start_ok : allowed start = true)
    (run : scanFrom mask allowed base width index start = some result) :
    (result : ℤ) = primes ((base+index+width : ℕ) : ℤ) ∧
      ∀ j ≤ width, allowed (primes ((base+index+j : ℕ) : ℤ)).toNat = true := by
  induction width generalizing index start with
  | zero =>
    simp only [scanFrom, Option.some.injEq] at run
    subst result
    refine ⟨by simpa using initial, ?_⟩
    intro j hj
    have index_eq : base+index+j = base+index := by omega
    rw [index_eq, ← initial, Int.toNat_natCast]
    exact start_ok
  | succ width ih =>
    let next := if mask.testBit index then start else start+(base+1+index)
    change (if mask.testBit index || allowed next then
      scanFrom mask allowed base width (index+1) next else none) = some result at run
    have check : (mask.testBit index || allowed next) = true := by
      by_contra failed
      simp [failed] at run
    have runNext : scanFrom mask allowed base width (index+1) next = some result := by
      simpa [check] using run
    have allowedNext : allowed next = true := by
      rcases Bool.or_eq_true_iff.mp check with marked | accepted
      · simpa [next, marked] using start_ok
      · exact accepted
    have here : mask.testBit index = false ↔ (base+1+index).Prime := by
      simpa using correct 0 (by omega)
    have nextExact : (next : ℤ) = primes ((base+(index+1) : ℕ) : ℤ) := by
      rw [show base+(index+1) = (base+index)+1 by omega, primes_step, ← initial]
      have endpoint : base+index+1 = base+1+index := by omega
      rw [endpoint]
      cases bit : mask.testBit index with
      | false =>
        have hp := here.mp bit
        simp [next, bit, hp]
      | true =>
        have hp : ¬ (base+1+index).Prime := by simp [bit] at here; exact here
        simp [next, bit, hp]
    have correctNext :
        ∀ j < width, mask.testBit (index+1+j) = false ↔ (base+1+(index+1+j)).Prime := by
      intro j hj
      simpa only [Nat.add_assoc, Nat.add_comm 1 j] using correct (j+1) (by omega)
    obtain ⟨final, covered⟩ := ih correctNext nextExact allowedNext runNext
    refine ⟨?_, ?_⟩
    · rwa [show base+index+width.succ = base+(index+1)+width by omega]
    · intro j hj
      cases j with
      | zero =>
        rw [Nat.add_zero, ← initial, Int.toNat_natCast]
        exact start_ok
      | succ j =>
        have w : base+index+j.succ = base+(index+1)+j := by omega
        rw [w]
        exact covered j (by omega)

/-- A successful scan with a correct mask computes the actual prime sum and
certifies the predicate at every prefix of the block, including plateaux. -/
theorem scan_sound {mask base width start result : ℕ} {allowed : ℕ → Bool}
    (correct : ∀ i < width, mask.testBit i = false ↔ (base+1+i).Prime)
    (initial : (start : ℤ) = primes (base : ℤ))
    (start_ok : allowed start = true)
    (run : scan mask allowed base width start = some result) :
    (result : ℤ) = primes ((base+width : ℕ) : ℤ) ∧
      ∀ i ≤ width, allowed (primes ((base+i : ℕ) : ℤ)).toNat = true := by
  simpa [scan] using scanFrom_sound (index := 0)
    (by simpa using correct) (by simpa using initial) start_ok run

private theorem others_mono : Monotone others := by
  intro a b hab
  unfold others
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro z hz
    obtain ⟨mem,pred⟩ := Finset.mem_filter.mp hz
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp mem
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨lo,hi.trans hab⟩,pred⟩
  · intro z hz _
    have bound := (Finset.mem_Icc.mp (Finset.mem_filter.mp hz).1).1
    omega

/-- This prime-prefix sum certifies two consecutive nonprime-prefix values
on opposite sides of the candidate. -/
theorem nonprime_candidate_excluded_of_prime_sum
    (value : primes (343101 : ℤ) = 4811907078) : (54047322253 : ℤ) ∉ nonprimeSums := by
  have composite : ¬ (343101 : ℕ).Prime := by
    rw [show (343101 : ℕ) = 3*114367 by norm_num]
    exact Nat.not_prime_mul (by norm_num) (by norm_num)
  have prec := primes_step 343100
  have primeBefore : primes (343100 : ℤ) = 4811907078 := by
    simpa [composite, value] using prec.symm
  have before : others (343100 : ℤ) = 54047069472 := by
    have sum := partition (343100 : ℤ)
    have whole := twice_total 343100
    norm_num at whole
    omega
  have after : others (343101 : ℤ) = 54047412573 := by
    have sum := partition (343101 : ℤ)
    have whole := twice_total 343101
    norm_num at whole
    omega
  rintro ⟨b, _, hsum⟩
  change (54047322253 : ℤ) = others b at hsum
  by_cases h : b ≤ 343100
  · have bound := others_mono h
    omega
  · have bound := others_mono (show (343101 : ℤ) ≤ b by omega)
    omega

/-- The endpoint can be supplied by a correct masked scan of any final block. -/
theorem nonprime_candidate_excluded_of_scan {mask base width start : ℕ}
    (ends_here : base+width = 343101)
    (correct : ∀ i < width, mask.testBit i = false ↔ (base+1+i).Prime)
    (initial : (start : ℤ) = primes (base : ℤ))
    (run : scan mask (fun _ => true) base width start = some 4811907078) :
    (54047322253 : ℤ) ∉ nonprimeSums := by
  have endpoint := (scan_sound correct initial rfl run).1
  rw [ends_here] at endpoint
  exact nonprime_candidate_excluded_of_prime_sum endpoint.symm

end OMA.S_mo_212985.BitSieve
