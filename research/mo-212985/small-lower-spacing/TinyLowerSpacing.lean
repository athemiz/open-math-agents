import CotaPonderadaDosPrimos
import Mathlib.Data.Nat.Sqrt

namespace OMA.S_mo_212985.TinyLowerSpacing

open Progress

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private theorem weighted_mono (first : ℤ) (keep : ℤ → Prop) [DecidablePred keep]
    (nonnegative : 0 ≤ first) :
    Monotone (fun b : ℤ => ∑ n ∈ (Finset.Icc first b).filter keep, n) := by
  intro a b order
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n member
    obtain ⟨band, label⟩ := Finset.mem_filter.mp member
    obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp band
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨lo, hi.trans order⟩, label⟩
  · intro n member _
    exact nonnegative.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp member).1).1

private theorem primes_mono : Monotone primes := weighted_mono 2 _ (by decide)
private theorem others_mono : Monotone others := weighted_mono 1 _ (by decide)

private theorem primes_succ (n : ℕ) :
    primes (↑(n+1) : ℤ) = primes (n : ℤ) + (if (n+1).Prime then (↑(n+1) : ℤ) else 0) := by
  rw [TerminalPrimePower.primes_eq_sum_primesLE, TerminalPrimePower.primes_eq_sum_primesLE, Nat.primesLE_succ]
  by_cases prime : (n+1).Prime
  · simp only [if_pos prime, Finset.sum_insert (Nat.notMem_primesLE _), add_comm]
  · simp [prime]

private theorem total_succ (n : ℕ) : total (↑(n+1) : ℤ) = total (n : ℤ) + (↑(n+1) : ℤ) := by
  have next := twice_total (n+1)
  push_cast at next ⊢
  nlinarith only [twice_total n, next]

private theorem others_succ (n : ℕ) :
    others (↑(n+1) : ℤ) = others (n : ℤ) + (if (n+1).Prime then 0 else (↑(n+1) : ℤ)) := by
  have old := partition (n : ℤ)
  have new := partition (↑(n+1) : ℤ)
  rw [primes_succ, total_succ] at new
  by_cases h : (n+1).Prime
  · simp only [if_pos h] at new ⊢
    omega
  · simp only [if_neg h] at new ⊢
    omega

-- The kernel can decide primality by testing only divisors up to the square root.
private def sqrtPrime (n : ℕ) : Decidable n.Prime :=
  decidable_of_iff' (2 ≤ n ∧ ∀ d < n.sqrt + 1, 2 ≤ d → ¬ d ∣ n) (by
    rw [Nat.prime_def_le_sqrt]
    simp only [Nat.lt_succ_iff]
    tauto)

private def mass : ℕ → ℕ
  | 0 => 0
  | n+1 => mass n + @ite ℕ (n+1).Prime (sqrtPrime (n+1)) (n+1) 0

private theorem mass_eq (n : ℕ) : primes (n : ℤ) = (mass n : ℤ) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [mass, primes_succ, ih, Nat.cast_add]
    split <;> simp_all

private theorem prime_values :
    primes (0 : ℤ) = 0 ∧ primes (2 : ℤ) = 2 ∧ primes (11 : ℤ) = 28 ∧ primes (59 : ℤ) = 440 ∧
      primes (347 : ℤ) = 10538 ∧ primes (1000 : ℤ) = 76127 ∧ primes (2467 : ℤ) = 415862 := by
  have checks : mass 0 = 0 ∧ mass 2 = 2 ∧ mass 11 = 28 ∧ mass 59 = 440 ∧ mass 347 = 10538 ∧
      mass 1000 = 76127 ∧ mass 2467 = 415862 := by decide +kernel
  rcases checks with ⟨a, b, c, d, e, f, g⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (mass_eq 0).trans (congrArg (fun x : ℕ => (x : ℤ)) a)
  · exact (mass_eq 2).trans (congrArg (fun x : ℕ => (x : ℤ)) b)
  · exact (mass_eq 11).trans (congrArg (fun x : ℕ => (x : ℤ)) c)
  · exact (mass_eq 59).trans (congrArg (fun x : ℕ => (x : ℤ)) d)
  · exact (mass_eq 347).trans (congrArg (fun x : ℕ => (x : ℤ)) e)
  · exact (mass_eq 1000).trans (congrArg (fun x : ℕ => (x : ℤ)) f)
  · exact (mass_eq 2467).trans (congrArg (fun x : ℕ => (x : ℤ)) g)

theorem others_at_1000 : others (1000 : ℤ) = 424373 := by
  have mass := partition (1000 : ℤ)
  have full := twice_total 1000
  have prime := prime_values.2.2.2.2.2.1
  rw [prime] at mass
  norm_num at full
  omega

private abbrev smallValue (n : ℤ) : Prop :=
  n = 0 ∨ n = 1 ∨ n = 28 ∨ n = 435 ∨ n = 10296 ∨ n = 415416

private def admissible (c : ℕ) : Bool := decide ((8*c+1).sqrt^2 ≠ 8*c+1 ∨ smallValue (c : ℤ))

private def scan : ℕ → ℕ → ℕ → Bool
  | _, 0, c => admissible c
  | base, width+1, c => admissible c &&
      scan (base+1) width (c + @ite ℕ (base+1).Prime (sqrtPrime (base+1)) 0 (base+1))

private theorem scan_sound {base width c b : ℕ} (initial : others (base : ℤ) = (c : ℤ))
    (pass : scan base width c = true) (left : base ≤ b) (right : b ≤ base+width) :
    ∃ y : ℕ, others (b : ℤ) = (y : ℤ) ∧ admissible y = true := by
  induction width generalizing base c with
  | zero =>
    have eq : b = base := by omega
    subst b
    exact ⟨c, initial, pass⟩
  | succ w ih =>
    let next := c + @ite ℕ (base+1).Prime (sqrtPrime (base+1)) 0 (base+1)
    change (admissible c && scan (base+1) w next) = true at pass
    obtain ⟨here, rest⟩ := Bool.and_eq_true_iff.mp pass
    by_cases eq : b = base
    · subst b
      exact ⟨c, initial, here⟩
    · have step : others (↑(base+1) : ℤ) = (next : ℤ) := by
        dsimp only [next]
        rw [others_succ, initial, Nat.cast_add]
        split <;> simp_all
      exact ih step rest (by omega) (by omega)

private theorem small_value_classified {t b : ℕ} (small : b < 1000)
    (first : total (t : ℤ) = others (b : ℤ)) : smallValue (total (t : ℤ)) := by
  have scanned : scan 0 999 0 = true := by decide +kernel
  have zero : others (0 : ℤ) = 0 := by decide
  obtain ⟨y, point, passed⟩ := scan_sound zero scanned (Nat.zero_le b) (by omega)
  have twice : 2*(y : ℤ) = (t : ℤ)*((t : ℤ)+1) := by
    rw [← point, ← first]
    exact twice_total t
  have natTwice : 2*y = t*(t+1) := by exact_mod_cast twice
  have disc : 8*y+1 = (2*t+1)^2 := by nlinarith only [natTwice]
  have square : (8*y+1).sqrt^2 = 8*y+1 := by rw [disc, Nat.sqrt_eq']
  have accepted : (8*y+1).sqrt^2 ≠ 8*y+1 ∨ smallValue (y : ℤ) := of_decide_eq_true passed
  have yes : smallValue (y : ℤ) := accepted.resolve_left (not_not.mpr square)
  rwa [first, point]

private theorem jump_top_le {p q : ℕ} {Y : ℤ} (prime : p.Prime)
    (lower : primes (p : ℤ) - (p : ℤ) < Y) (cover : Y ≤ primes (q : ℤ)) :
    primes (p : ℤ) ≤ primes (q : ℤ) := by
  apply primes_mono
  by_contra! after
  have step := primes_succ (p-1)
  have pos := prime.pos
  rw [show p-1+1 = p by omega, if_pos prime] at step
  have mass := primes_mono (show (q : ℤ) ≤ (↑(p-1 : ℕ) : ℤ) by omega)
  omega

/-- For a genuine lower value below cutoff 1000, the top of its upper
prime jump is below the very next lower boundary. -/
theorem prime_jump_below_1000 {t b p : ℕ} (small : b < 1000)
    (first : total (t : ℤ) = others (b : ℤ)) (prime : p.Prime)
    (lower : primes (p : ℤ) - (p : ℤ) < total (t : ℤ)) :
    primes (p : ℤ) < others (1000 : ℤ) := by
  have y := small_value_classified small first
  have bound : total (t : ℤ) ≤ (415862 : ℤ) := by rcases y with h|h|h|h|h|h <;> omega
  have endSum := prime_values.2.2.2.2.2.2
  have cover : total (t : ℤ) ≤ primes (2467 : ℤ) := by rw [endSum]; exact bound
  have top := jump_top_le (q := 2467) prime lower cover
  change primes (p : ℤ) ≤ primes (2467 : ℤ) at top
  rw [endSum] at top
  rw [others_at_1000]
  omega

/-- In the small-cutoff regime, two distinct genuine lower values
cannot occupy the same half-open prime jump. -/
theorem no_larger_lower_pair_in_jump {t b t' b' p : ℕ} (small : b < 1000)
    (first : total (t : ℤ) = others (b : ℤ)) (prime : p.Prime)
    (lower : primes (p : ℤ) - (p : ℤ) < total (t : ℤ))
    (rise : total (t : ℤ) < total (t' : ℤ))
    (upper : total (t' : ℤ) ≤ primes (p : ℤ))
    (second : total (t' : ℤ) = others (b' : ℤ)) : False := by
  have top := prime_jump_below_1000 small first prime lower
  have small' : b' < 1000 := by
    by_contra! large
    have fence := others_mono (show (1000 : ℤ) ≤ (b' : ℤ) by omega)
    rw [← second] at fence
    omega
  have left := small_value_classified small first
  have right := small_value_classified small' second
  obtain ⟨sum0, sum2, sum11, sum59, sum347, _, sum2467⟩ := prime_values
  have cap (q : ℕ) (x : ℤ) (sum : primes (q : ℤ) = x) (reach : total (t : ℤ) ≤ x) : total (t' : ℤ) ≤ x := by
    have enough : total (t : ℤ) ≤ primes (q : ℤ) := by rwa [sum]
    exact (upper.trans (jump_top_le prime lower enough)).trans sum.le
  rcases left with h|h|h|h|h|h
  · have endBound := cap 0 _ sum0 (by omega)
    omega
  · have endBound := cap 2 _ sum2 (by omega)
    rcases right with k|k|k|k|k|k <;> omega
  · have endBound := cap 11 _ sum11 (by omega)
    omega
  · have endBound := cap 59 _ sum59 (by omega)
    rcases right with k|k|k|k|k|k <;> omega
  · have endBound := cap 347 _ sum347 (by omega)
    rcases right with k|k|k|k|k|k <;> omega
  · have endBound := cap 2467 _ sum2467 (by omega)
    rcases right with k|k|k|k|k|k <;> omega

#print axioms others_at_1000
#print axioms prime_jump_below_1000
#print axioms no_larger_lower_pair_in_jump

end OMA.S_mo_212985.TinyLowerSpacing
