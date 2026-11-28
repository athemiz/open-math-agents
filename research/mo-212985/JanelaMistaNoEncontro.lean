import CotaPonderadaDosPrimos
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort

namespace OMA.S_mo_212985.ExactMixedWindow

open Progress
open scoped BigOperators

private theorem triangular_step (n : ℕ) :
    total ((n + 1 : ℕ) : ℤ) = total (n : ℤ) + (n : ℤ) + 1 := by
  have next := twice_total (n + 1)
  push_cast at next ⊢
  nlinarith only [next, twice_total n]

private theorem triangular_add (B m : ℕ) :
    total ((B + m : ℕ) : ℤ) = total (B : ℤ) +
      ∑ i : Fin m, ((B : ℤ) + (i.val : ℤ) + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have next := triangular_step (B + m)
    rw [ih] at next
    simpa [Nat.cast_add, Nat.add_assoc, add_assoc] using next

private theorem rank_lower {B m : ℕ} {q : Fin m → ℕ} (sorted : StrictMono q)
    (above : ∀ i, B < q i) (i : Fin m) : B + i.val + 1 ≤ q i := by
  cases m with
  | zero => exact i.elim0
  | succ m =>
    induction i using Fin.induction with
    | zero => simpa using above (0 : Fin (m + 1))
    | succ j ih =>
      have step : q j.castSucc < q j.succ := sorted (by simp [Fin.lt_def])
      simp only [Fin.val_castSucc, Fin.val_succ] at ih ⊢
      omega

/-- The sum of nearby added odd primes lies between consecutive triangular sums. -/
theorem triangular_band_above {B H m : ℕ} {q : Fin m → ℕ}
    (sorted : StrictMono q) (above : ∀ i, B < q i) (below : ∀ i, q i ≤ B + H)
    (odd : ∀ i, Odd (q i)) (small : H ^ 2 < B - H + 1) :
    let S := total (B : ℤ) + ∑ i : Fin m, (q i : ℤ)
    total ((B + m : ℕ) : ℤ) ≤ S ∧ S < total ((B + m + 1 : ℕ) : ℤ) ∧
      (S = total ((B + m : ℕ) : ℤ) ↔ m = 0 ∨ (m = 1 ∧ ∃ i, q i = B + 1)) := by
  dsimp only
  have rank := fun i => rank_lower sorted above i
  have count : m ≤ H := by
    cases m with
    | zero => exact Nat.zero_le _
    | succ m =>
      have a := rank (Fin.last m)
      have b := below (Fin.last m)
      simp only [Fin.val_last] at a
      omega
  have sumLow : (∑ i : Fin m, ((B : ℤ) + (i.val : ℤ) + 1)) ≤ ∑ i : Fin m, (q i : ℤ) := by
    apply Finset.sum_le_sum
    intro i _
    exact_mod_cast rank i
  have sumHigh : (∑ i : Fin m, (q i : ℤ)) ≤
      ∑ i : Fin m, ((B : ℤ) + (i.val : ℤ) + 1 + H) := by
    apply Finset.sum_le_sum
    intro i _
    have hi : (q i : ℤ) ≤ (B : ℤ) + H := by exact_mod_cast below i
    exact hi.trans (by omega)
  rw [Finset.sum_add_distrib] at sumHigh
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at sumHigh
  have mulBound : (m : ℤ) * H ≤ (H : ℤ) ^ 2 := by
    simpa [pow_two] using mul_le_mul_of_nonneg_right (show (m : ℤ) ≤ H by exact_mod_cast count)
      (Int.natCast_nonneg H)
  have marginNat : H ^ 2 < B + m + 1 := small.trans_le (by omega)
  have margin : (H : ℤ) ^ 2 < (B : ℤ) + m + 1 := by exact_mod_cast marginNat
  have next := triangular_step (B + m)
  push_cast at next
  have formula := triangular_add B m
  push_cast at formula ⊢
  refine ⟨by omega, by linarith only [sumHigh, mulBound, margin, next, formula], ?_⟩
  constructor
  · intro equal
    have every (i : Fin m) : q i = B + i.val + 1 := by
      by_contra! ne
      have hi : ((B : ℤ) + (i.val : ℤ) + 1) < (q i : ℤ) := by
        exact_mod_cast (lt_of_le_of_ne (rank i) ne.symm)
      have strict : (∑ i : Fin m, ((B : ℤ) + (i.val : ℤ) + 1)) < ∑ i : Fin m, (q i : ℤ) :=
        Finset.sum_lt_sum (fun j _ => by exact_mod_cast rank j) ⟨i, Finset.mem_univ i, hi⟩
      omega
    by_cases zero : m = 0
    · exact Or.inl zero
    have one : m = 1 := by
      by_contra! ne
      let i₀ : Fin m := ⟨0, by omega⟩
      let i₁ : Fin m := ⟨1, by omega⟩
      have h₀ := Nat.odd_iff.mp (odd i₀)
      have h₁ := Nat.odd_iff.mp (odd i₁)
      rw [every i₀] at h₀
      rw [every i₁] at h₁
      change (B + 0 + 1) % 2 = 1 at h₀
      change (B + 1 + 1) % 2 = 1 at h₁
      omega
    exact Or.inr ⟨one, ⟨⟨0, by omega⟩, by simpa using every ⟨0, by omega⟩⟩⟩
  · rintro (rfl | ⟨rfl, i, hi⟩)
    · simp
    · have iz : i = 0 := Subsingleton.elim _ _
      subst i
      simpa [Fin.sum_univ_one, hi, Nat.cast_add, add_assoc] using (triangular_step B).symm

#print axioms triangular_band_above

/-- Interpret the upper-side band using the actual prime prefixes at a nonprime match. -/
theorem mixed_prime_prefix_above {B b H : ℕ} {Y : ℤ} (large : 2 ≤ B)
    (above : B ≤ b) (below : b ≤ B + H) (small : H ^ 2 < B - H + 1)
    (exactMatch : Y = others (B : ℤ)) :
    let m := (Nat.primesLE b \ Nat.primesLE B).card
    total ((B + m : ℕ) : ℤ) ≤ Y + primes (b : ℤ) ∧
    Y + primes (b : ℤ) < total ((B + m + 1 : ℕ) : ℤ) ∧
    (Y + primes (b : ℤ) = total ((B + m : ℕ) : ℤ) ↔
      m = 0 ∨ (m = 1 ∧ (B + 1).Prime ∧ B + 1 ≤ b)) := by
  dsimp only
  let Q := Nat.primesLE b \ Nat.primesLE B
  let e := Q.orderEmbOfFin rfl
  have mem {q : ℕ} : q ∈ Q ↔ B < q ∧ q ≤ b ∧ q.Prime := by
    simp only [Q, Finset.mem_sdiff, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨hi, hp⟩, np⟩
      exact ⟨not_le.mp (fun lo => np ⟨lo, hp⟩), hi, hp⟩
    · rintro ⟨lo, hi, hp⟩
      exact ⟨⟨hi, hp⟩, fun hpB => lo.not_ge hpB.1⟩
  have belongs (i : Fin Q.card) : B < e i ∧ e i ≤ b ∧ (e i).Prime :=
    mem.mp (Q.orderEmbOfFin_mem rfl i)
  have reindex : (∑ i : Fin Q.card, (e i : ℤ)) = ∑ q ∈ Q, (q : ℤ) := by
    calc
      _ = ∑ q ∈ Finset.univ.map e.toEmbedding, (q : ℤ) := by rw [Finset.sum_map]; rfl
      _ = _ := by rw [show e = Q.orderEmbOfFin rfl from rfl, Finset.map_orderEmbOfFin_univ]
  have subset : Nat.primesLE B ⊆ Nat.primesLE b := by
    intro q hq
    obtain ⟨lo, hp⟩ := Nat.mem_primesLE.mp hq
    exact Nat.mem_primesLE.mpr ⟨lo.trans above, hp⟩
  have sumSplit : primes (b : ℤ) = primes (B : ℤ) + ∑ q ∈ Q, (q : ℤ) := by
    rw [TerminalPrimePower.primes_eq_sum_primesLE, TerminalPrimePower.primes_eq_sum_primesLE]
    rw [add_comm]
    exact (Finset.sum_sdiff (f := fun q : ℕ => (q : ℤ)) subset).symm
  have hY : Y + primes (b : ℤ) = total (B : ℤ) + ∑ i : Fin Q.card, (e i : ℤ) := by
    linarith only [exactMatch, sumSplit, reindex, partition (B : ℤ)]
  have exceptional : (∃ i : Fin Q.card, e i = B + 1) ↔ (B + 1).Prime ∧ B + 1 ≤ b := by
    change (B + 1) ∈ Set.range e ↔ _
    rw [show e = Q.orderEmbOfFin rfl from rfl, Finset.range_orderEmbOfFin]
    change (B + 1) ∈ Q ↔ _
    rw [mem]
    exact ⟨fun h => ⟨h.2.2, h.2.1⟩, fun h => ⟨Nat.lt_succ_self B, h.2, h.1⟩⟩
  rw [hY]
  simpa only [exceptional, Q] using
    (triangular_band_above e.strictMono (fun i => (belongs i).1)
      (fun i => (belongs i).2.1.trans below)
      (fun i => (belongs i).2.2.odd_of_ne_two (by have := (belongs i).1; omega)) small)

#print axioms mixed_prime_prefix_above

private theorem triangular_subtract (B m : ℕ) (room : m ≤ B) :
    total (B : ℤ) = total ((B - m : ℕ) : ℤ) + ∑ i : Fin m, ((B : ℤ) - (i.val : ℤ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have index : B - m = B - (m + 1) + 1 := by omega
    have step := triangular_step (B - (m + 1))
    rw [← index] at step
    have rank : ((B - (m + 1) : ℕ) : ℤ) + 1 = (B : ℤ) - m := by omega
    linarith only [ih (by omega), step, rank]

/-- The lower-side triangular band for decreasing removals strictly below the cutoff. -/
theorem triangular_band_below {B H m : ℕ} {q : Fin m → ℕ}
    (sorted : StrictAnti q) (far : ∀ i, B - H ≤ q i) (near : ∀ i, q i < B)
    (small : H ^ 2 < B - H + 1) :
    let S := total (B : ℤ) - ∑ i : Fin m, (q i : ℤ)
    total ((B - m : ℕ) : ℤ) ≤ S ∧ S < total ((B - m + 1 : ℕ) : ℤ) ∧
      (S = total ((B - m : ℕ) : ℤ) ↔ m = 0) := by
  dsimp only
  let distance (i : Fin m) := B - q i
  have ordered : StrictMono distance := by
    intro i j hij
    have h := sorted hij
    have hi := near i
    dsimp [distance]
    omega
  have positive (i : Fin m) : 0 < distance i := by
    have hi := near i
    dsimp [distance]
    omega
  have rank (i : Fin m) : i.val + 1 ≤ B - q i := by
    simpa [distance] using rank_lower ordered positive i
  have counts : m ≤ H ∧ m ≤ B := by
    cases m with
    | zero => omega
    | succ m =>
      have h₁ := rank (Fin.last m)
      have h₂ := far (Fin.last m)
      simp only [Fin.val_last] at h₁
      omega
  have termLt (i : Fin m) : (q i : ℤ) < (B : ℤ) - (i.val : ℤ) := by
    have h₁ := rank i
    have h₂ := near i
    omega
  have sumLow : (∑ i : Fin m, (q i : ℤ)) ≤ ∑ i : Fin m, ((B : ℤ) - (i.val : ℤ)) :=
    Finset.sum_le_sum (fun i _ => (termLt i).le)
  have sumHigh : (∑ i : Fin m, ((B : ℤ) - (i.val : ℤ))) ≤ ∑ i : Fin m, ((q i : ℤ) + H) := by
    apply Finset.sum_le_sum
    intro i _
    have hi := far i
    omega
  rw [Finset.sum_add_distrib] at sumHigh
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at sumHigh
  have mulBound : (m : ℤ) * H ≤ (H : ℤ) ^ 2 := by
    simpa [pow_two] using mul_le_mul_of_nonneg_right (show (m : ℤ) ≤ H by exact_mod_cast counts.1)
      (Int.natCast_nonneg H)
  have marginNat : H ^ 2 < B - m + 1 := small.trans_le (by have hm := counts.1; omega)
  have margin : (H : ℤ) ^ 2 < ((B - m : ℕ) : ℤ) + 1 := by exact_mod_cast marginNat
  have formula := triangular_subtract B m counts.2
  have next := triangular_step (B - m)
  refine ⟨by linarith only [formula, sumLow], by linarith only [formula, sumHigh, next, margin, mulBound], ?_⟩
  constructor
  · intro equal
    by_contra! ne
    let i : Fin m := ⟨0, by omega⟩
    have h : (∑ i : Fin m, (q i : ℤ)) < ∑ i : Fin m, ((B : ℤ) - (i.val : ℤ)) :=
      Finset.sum_lt_sum (fun j _ => (termLt j).le) ⟨i, Finset.mem_univ i, termLt i⟩
    linarith only [h, formula, equal]
  · rintro rfl
    simp

/-- The lower-side band for the actual prime prefixes at a nonprime match. -/
theorem mixed_prime_prefix_below {B b H : ℕ} {Y : ℤ} (notPrime : ¬ B.Prime)
    (above : B - H ≤ b) (below : b ≤ B) (small : H ^ 2 < B - H + 1)
    (exactMatch : Y = others (B : ℤ)) :
    let m := (Nat.primesLE B \ Nat.primesLE b).card
    total ((B - m : ℕ) : ℤ) ≤ Y + primes (b : ℤ) ∧
    Y + primes (b : ℤ) < total ((B - m + 1 : ℕ) : ℤ) ∧
    (Y + primes (b : ℤ) = total ((B - m : ℕ) : ℤ) ↔ m = 0) := by
  dsimp only
  let Q := Nat.primesLE B \ Nat.primesLE b
  let e := Q.orderEmbOfFin rfl
  let q (i : Fin Q.card) := e i.rev
  have sorted : StrictAnti q := fun _ _ hij => e.strictMono (Fin.rev_strictAnti hij)
  have lies (i : Fin Q.card) : B - H ≤ q i ∧ q i < B := by
    have h : q i ∈ Q := Q.orderEmbOfFin_mem rfl i.rev
    simp only [Q, Finset.mem_sdiff, Nat.mem_primesLE] at h
    obtain ⟨⟨hi, hp⟩, notLow⟩ := h
    have lo : b < q i := not_le.mp (fun qle => notLow ⟨qle, hp⟩)
    refine ⟨above.trans lo.le, lt_of_le_of_ne hi ?_⟩
    intro eq
    exact notPrime (eq ▸ hp)
  have reordered : (∑ i : Fin Q.card, (q i : ℤ)) = ∑ i : Fin Q.card, (e i : ℤ) :=
    Equiv.sum_comp Fin.revPerm (fun i => (e i : ℤ))
  have reindex : (∑ i : Fin Q.card, (q i : ℤ)) = ∑ p ∈ Q, (p : ℤ) := by
    calc
      _ = ∑ i : Fin Q.card, (e i : ℤ) := reordered
      _ = ∑ p ∈ Finset.univ.map e.toEmbedding, (p : ℤ) := by rw [Finset.sum_map]; rfl
      _ = _ := by rw [show e = Q.orderEmbOfFin rfl from rfl, Finset.map_orderEmbOfFin_univ]
  have subset : Nat.primesLE b ⊆ Nat.primesLE B := by
    intro p hp
    obtain ⟨lo, prime⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨lo.trans below, prime⟩
  have sumSplit : primes (B : ℤ) = (∑ p ∈ Q, (p : ℤ)) + primes (b : ℤ) := by
    rw [TerminalPrimePower.primes_eq_sum_primesLE, TerminalPrimePower.primes_eq_sum_primesLE]
    exact (Finset.sum_sdiff (f := fun p : ℕ => (p : ℤ)) subset).symm
  have hY : Y + primes (b : ℤ) = total (B : ℤ) - ∑ i : Fin Q.card, (q i : ℤ) := by
    linarith only [exactMatch, sumSplit, reindex, partition (B : ℤ)]
  rw [hY]
  exact triangular_band_below sorted (fun i => (lies i).1) (fun i => (lies i).2) small

#print axioms triangular_band_below
#print axioms mixed_prime_prefix_below

private theorem triangular_index_in_band {a t : ℕ}
    (lo : total (a : ℤ) ≤ total (t : ℤ))
    (hi : total (t : ℤ) < total ((a + 1 : ℕ) : ℤ)) : t = a := by
  have increasing : StrictMono (fun n : ℕ => total (n : ℤ)) := by
    apply strictMono_nat_of_lt_succ
    intro n
    have step := triangular_step n
    change total (n : ℤ) < total ((n + 1 : ℕ) : ℤ)
    omega
  have ht₁ := increasing.le_iff_le.mp lo
  have ht₂ := increasing.lt_iff_lt.mp hi
  omega

/-- Classify the triangular mixed values on the entire elementary window. -/
theorem mixed_prime_prefix_triangle_near_match {B b H t : ℕ} {Y : ℤ}
    (large : 2 ≤ B) (notPrime : ¬ B.Prime) (lo : B - H ≤ b) (hi : b ≤ B + H)
    (small : H ^ 2 < B - H + 1) (exactMatch : Y = others (B : ℤ)) :
    Y + primes (b : ℤ) = total (t : ℤ) ↔
      (t = B ∧ primes (b : ℤ) = primes (B : ℤ)) ∨
      (t = B + 1 ∧ (B + 1).Prime ∧ B + 1 ≤ b ∧ (Nat.primesLE b \ Nat.primesLE B).card = 1) := by
  constructor
  · intro hit
    by_cases upper : B ≤ b
    · let m := (Nat.primesLE b \ Nat.primesLE B).card
      have h := mixed_prime_prefix_above large upper hi small exactMatch
      have idx : t = B + m := triangular_index_in_band
        (by rw [← hit]; exact h.1) (by rw [← hit]; exact h.2.1)
      have exactBand := h.2.2.mp (by simpa only [idx] using hit)
      rcases exactBand with empty | ⟨singleton, prime, bd⟩
      · have eq : t = B := by simpa only [m, empty, Nat.add_zero] using idx
        rw [eq] at hit
        exact Or.inl ⟨eq, by linarith only [hit, exactMatch, partition (B : ℤ)]⟩
      · have eq : t = B + 1 := by simpa only [m, singleton] using idx
        exact Or.inr ⟨eq, prime, bd, singleton⟩
    · let m := (Nat.primesLE B \ Nat.primesLE b).card
      have h := mixed_prime_prefix_below notPrime lo (by omega : b ≤ B) small exactMatch
      have idx : t = B - m := triangular_index_in_band
        (by rw [← hit]; exact h.1) (by rw [← hit]; exact h.2.1)
      have empty := h.2.2.mp (by simpa only [idx] using hit)
      have eq : t = B := by simpa only [m, empty, Nat.sub_zero] using idx
      rw [eq] at hit
      exact Or.inl ⟨eq, by linarith only [hit, exactMatch, partition (B : ℤ)]⟩
  · rintro (⟨ht, samePrefix⟩ | ⟨ht, prime, bd, singleton⟩)
    · rw [ht]
      linarith only [samePrefix, exactMatch, partition (B : ℤ)]
    · rw [ht]
      have h := mixed_prime_prefix_above large (by omega : B ≤ b) hi small exactMatch
      simpa only [singleton] using h.2.2.mpr (Or.inr ⟨singleton, prime, bd⟩)

#print axioms mixed_prime_prefix_triangle_near_match

end OMA.S_mo_212985.ExactMixedWindow
