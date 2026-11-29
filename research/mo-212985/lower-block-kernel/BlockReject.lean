import CrivoEmBlocos
import CrivoDosFatoresInferiores

namespace OMA.S_mo_212985.LowerBlockKernel

open Progress LowerFactors

private theorem prefix_mono (first : ℤ) (keep : ℤ → Prop) [DecidablePred keep]
    (nonnegative : 0 ≤ first) :
    Monotone (fun b : ℤ => ∑ n ∈ (Finset.Icc first b).filter keep, n) := by
  intro a b order
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n member
    obtain ⟨band, labels⟩ := Finset.mem_filter.mp member
    obtain ⟨lower, upper⟩ := Finset.mem_Icc.mp band
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨lower, upper.trans order⟩, labels⟩
  · intro n member _
    exact nonnegative.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp member).1).1

private theorem primes_mono : Monotone primes := prefix_mono 2 _ (by decide)
private theorem others_mono : Monotone others := prefix_mono 1 _ (by decide)

private theorem primes_step {n : ℕ} (positive : 0 < n) :
    primes (↑(n+1) : ℤ) = primes (n : ℤ) +
      (if (n+1).Prime then (↑(n+1) : ℤ) else 0) := by
  have interval : Finset.Icc (2 : ℤ) (↑(n+1) : ℤ) =
      insert (↑(n+1) : ℤ) (Finset.Icc 2 (n : ℤ)) := by
    ext z
    simp only [Finset.mem_Icc, Finset.mem_insert, Nat.cast_succ]
    omega
  unfold primes
  rw [interval, Finset.filter_insert]
  by_cases p : (n+1).Prime <;> simp [p, add_comm]

private theorem total_step (n : ℕ) : total (↑(n+1) : ℤ) = total (n : ℤ) + (↑(n+1) : ℤ) := by
  have next := twice_total (n+1)
  push_cast at next ⊢
  nlinarith only [twice_total n, next]

private theorem others_step {n : ℕ} (positive : 0 < n) :
    others (↑(n+1) : ℤ) = others (n : ℤ) +
      (if (n+1).Prime then 0 else (↑(n+1) : ℤ)) := by
  have first := partition (n : ℤ)
  have second := partition (↑(n+1) : ℤ)
  rw [primes_step positive, total_step] at second
  by_cases p : (n+1).Prime
  · simp only [if_pos p] at second ⊢
    omega
  · simp only [if_neg p] at second ⊢
    omega

private theorem block_congr (b m : ℕ) (s s' : ℕ → ℕ) (start : ℤ)
    (same : ∀ i < m, s i = s' i) :
    OMA.NonprimeBlock.blockSum b s start m = OMA.NonprimeBlock.blockSum b s' start m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [OMA.NonprimeBlock.blockSum, OMA.NonprimeBlock.blockSum,
      ih (fun i hi => same i (by omega)), same m (by omega)]

private theorem tri_eq_total (t : ℕ) : OMA.NonprimeBlock.tri t = total (t : ℤ) := by
  induction t with
  | zero => decide
  | succ t ih => rw [OMA.NonprimeBlock.tri, ih, total_step, Nat.cast_add, Nat.cast_one, add_assoc]

/-- A prefix has `m` nonprime positions, with a skip count between zero
and the number of prime positions before it. Both counts have a lower
bound on their mass obtained by charging each position the base value. -/
private theorem block_representation (b w : ℕ) (positive : 0 < b) :
    ∃ m : ℕ, ∃ s : ℕ → ℕ, m ≤ w ∧ (∀ i < m, s i ≤ w - m) ∧
      others (↑(b+w) : ℤ) = OMA.NonprimeBlock.blockSum b s (others (b : ℤ)) m ∧
      (m : ℤ) * (b : ℤ) ≤ others (↑(b+w) : ℤ) - others (b : ℤ) ∧
      ((w-m : ℕ) : ℤ) * (b : ℤ) ≤ primes (↑(b+w) : ℤ) - primes (b : ℤ) := by
  induction w with
  | zero => exact ⟨0, fun _ => 0, by simp, by omega, by rfl, by simp, by simp⟩
  | succ w ih =>
    obtain ⟨m, s, count, skip, represented, lowOther, lowPrime⟩ := ih
    have ps := primes_step (n := b+w) (by omega : 0 < b+w)
    have cs := others_step (n := b+w) (by omega : 0 < b+w)
    by_cases p : (b+w+1).Prime
    · rw [if_pos p] at ps
      rw [if_pos p, add_zero] at cs
      refine ⟨m, s, by omega, fun i hi => (skip i hi).trans (by omega), ?_, ?_, ?_⟩
      · exact cs.trans represented
      · rwa [show b+w.succ = b+w+1 by omega, cs]
      · have more : ((w.succ-m : ℕ) : ℤ) = ((w-m : ℕ) : ℤ) + 1 := by omega
        rw [show b+w.succ = b+w+1 by omega, more, ps]
        have newPos : (b : ℤ) ≤ ((b+w+1 : ℕ) : ℤ) := by omega
        nlinarith only [lowPrime, newPos]
    · rw [if_neg p, add_zero] at ps
      rw [if_neg p] at cs
      let s' (i : ℕ) := if i = m then w-m else s i
      have same : ∀ i < m, s i = s' i := fun i hi => by simp [s', ne_of_lt hi]
      refine ⟨m+1, s', by omega, ?_, ?_, ?_, ?_⟩
      · intro i hi
        by_cases last : i = m
        · simp only [s', if_pos last]; omega
        · simp only [s', if_neg last]
          exact (skip i (by omega)).trans (by omega)
      · have earlier := block_congr b m s s' (others (b : ℤ)) same
        rw [show b+w.succ = b+w+1 by omega, cs, represented, earlier, OMA.NonprimeBlock.blockSum]
        simp only [s', if_pos rfl]
        have skipEq : ((w-m : ℕ) : ℤ) = (w : ℤ) - m := Nat.cast_sub count
        push_cast
        linarith only [skipEq]
      · rw [show b+w.succ = b+w+1 by omega, cs, Nat.cast_add, Nat.cast_one]
        have newPos : (b : ℤ) ≤ ((b+w+1 : ℕ) : ℤ) := by omega
        nlinarith only [lowOther, newPos]
      · rwa [show b+w.succ = b+w+1 by omega, show w.succ-(m+1) = w-m by omega, ps]

/-- A block is rejected when every permitted shift has a residue between
the two arcs of the original C filter. -/
def clearResidues (base t M K D : ℕ) (r : ℤ) : Bool :=
  (List.range (D+1)).all fun d =>
    let g := (base : ℤ) - t
    let residue := (r+(d : ℤ)*t) % g
    decide ((M : ℤ)*K < residue ∧ residue < g-((M : ℤ)*D+OMA.NonprimeBlock.tri D))

private theorem outside_arcs {x z g lo hi : ℤ} (gpos : 0 < g)
    (left : hi < x % g) (right : x % g < g-lo) (zLow : -lo ≤ z) (zHigh : z ≤ hi)
    (same : x ≡ z [ZMOD g]) : False := by
  have residue := Int.emod_nonneg x (ne_of_gt gpos)
  have residueSmall := Int.emod_lt_of_pos x gpos
  have equal : x % g = z % g := same
  by_cases sign : 0 ≤ z
  · rw [Int.emod_eq_of_lt sign (by omega)] at equal
    omega
  · have near : (z+g) % g = z+g := Int.emod_eq_of_lt (by omega) (by omega)
    rw [Int.add_emod_right] at near
    omega

/-- An accepted aggregate rejects every intervening lower cut. The
prime and nonprime caps come solely from the two certified endpoint sums. -/
theorem reject_block {base width t M K D : ℕ} {r : ℤ} (gap : t < base)
    (r0 : 0 ≤ r) (rt : r < (t : ℤ))
    (start : others (base : ℤ) = total (t : ℤ) - r)
    (primeCap : primes (↑(base+width) : ℤ) - primes (base : ℤ) < ((K : ℤ)+1)*base)
    (otherCap : others (↑(base+width) : ℤ) - others (base : ℤ) < ((M : ℤ)+1)*base)
    (cap : (M : ℤ)*((base : ℤ)-t+K) < ((D : ℤ)+1)*t)
    (run : clearResidues base t M K D r = true)
    {w : ℕ} (widthOK : w ≤ width) (index : ℕ) : others (↑(base+w) : ℤ) ≠ total (index : ℤ) := by
  obtain ⟨m, s, count, skips, represented, lowC, lowP⟩ := block_representation base w (by omega)
  have range : (↑(base+w : ℕ) : ℤ) ≤ (↑(base+width : ℕ) : ℤ) := by omega
  have nonprimeOrder := others_mono range
  have primeOrder := primes_mono range
  have boundM : m ≤ M := by
    by_contra! wide
    have masses := mul_le_mul_of_nonneg_right
      (show (M : ℤ)+1 ≤ (m : ℤ) by omega) (show 0 ≤ (base : ℤ) by omega)
    omega
  have boundK : w-m ≤ K := by
    by_contra! wide
    have masses := mul_le_mul_of_nonneg_right
      (show (K : ℤ)+1 ≤ ((w-m : ℕ) : ℤ) by omega) (show 0 ≤ (base : ℤ) by omega)
    omega
  intro hit
  rw [start, ← tri_eq_total] at represented
  rw [← tri_eq_total] at hit
  obtain ⟨d, _, dmax, z, zlo, zhi, eq⟩ := OMA.NonprimeBlock.necessary base t m M K D index s r
    gap.le r0 rt boundM (fun i iM => (skips i iM).trans boundK) cap (represented.symm.trans hit)
  have test := List.all_eq_true.mp run d (List.mem_range.mpr (by omega))
  exact outside_arcs (show 0 < (base : ℤ)-t by omega)
    (of_decide_eq_true test).1 (of_decide_eq_true test).2 zlo zhi eq

/-- Advance the usual lower-factor state using a single aggregate and its
residue check. No prime positions or factor bands are read by this proof. -/
theorem extend_aggregate {anchor base W P Q t M K D : ℕ} {r : ℤ}
    (old : State anchor base P) (newSum : primes (↑(base+W) : ℤ) = Q)
    (gap : t < base) (r0 : 0 ≤ r) (rt : r < (t : ℤ))
    (atStart : (base : ℤ)*((base : ℤ)+1)-2*(P : ℤ) = (t : ℤ)*((t : ℤ)+1)-2*r)
    (primeCap : (Q : ℤ)-P < ((K : ℤ)+1)*base)
    (otherCap : (↑(base+W : ℕ) : ℤ)*((↑(base+W : ℕ) : ℤ)+1)-
      (base : ℤ)*((base : ℤ)+1)-2*((Q : ℤ)-P) < 2*((M : ℤ)+1)*base)
    (cap : (M : ℤ)*((base : ℤ)-t+K) < ((D : ℤ)+1)*t)
    (run : clearResidues base t M K D r = true) : State anchor (base+W) Q := by
  have start : others (base : ℤ) = total (t : ℤ) - r := by
    have both := partition (base : ℤ)
    rw [old.known] at both
    nlinarith only [both, atStart, twice_total base, twice_total t]
  have massP : primes (↑(base+W) : ℤ) - primes (base : ℤ) < ((K : ℤ)+1)*base := by
    rwa [newSum, old.known]
  have massC : others (↑(base+W) : ℤ) - others (base : ℤ) < ((M : ℤ)+1)*base := by
    have first := partition (base : ℤ)
    have second := partition (↑(base+W) : ℤ)
    rw [old.known] at first
    rw [newSum] at second
    nlinarith only [otherCap, first, second, twice_total base, twice_total (base+W)]
  refine ⟨newSum, ?_⟩
  intro b left right nonprime index
  by_cases prior : b ≤ base
  · exact old.clear b left prior nonprime index
  · have location : base + (b-base) = b := by omega
    simpa only [location] using
      (reject_block gap r0 rt start massP massC cap run (w := b-base) (by omega) index)

#print axioms reject_block
#print axioms extend_aggregate

end OMA.S_mo_212985.LowerBlockKernel
