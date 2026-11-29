import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Order.Interval.Finset.Nat
import Lean.Elab.Tactic.Omega

namespace OMA.S_mo_212985.LegendreSieve

open scoped BigOperators

/-- At level `p`, all primes and the composites with least prime factor
at least `p` remain. The terms start at two. -/
def siftedTerms (v p : ℕ) : Finset ℕ :=
  (Finset.Icc 2 v).filter fun n => n.Prime ∨ p ≤ n.minFac

/-- The weighted sum at level `p` in the prime-preserving sieve. -/
def S (v p : ℕ) : ℕ := ∑ n ∈ siftedTerms v p, n

private def removed (v p : ℕ) : Finset ℕ :=
  (Finset.Icc 2 v).filter fun n => ¬ n.Prime ∧ n.minFac = p

private def roughTail (v p : ℕ) : Finset ℕ :=
  (Finset.Icc p v).filter fun n => p ≤ n.minFac

private theorem sifted_step_partition (v p : ℕ) :
    siftedTerms v p = siftedTerms v (p + 1) ∪ removed v p := by
  ext n
  simp only [siftedTerms, removed, Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨hn, hprime | hf⟩
    · exact Or.inl ⟨hn, Or.inl hprime⟩
    · by_cases bigger : p + 1 ≤ n.minFac
      · exact Or.inl ⟨hn, Or.inr bigger⟩
      by_cases hprime : n.Prime
      · exact Or.inl ⟨hn, Or.inl hprime⟩
      · exact Or.inr ⟨hn, hprime, by omega⟩
  · rintro (⟨hn, hprime | hf⟩ | ⟨hn, _, hf⟩)
    · exact ⟨hn, Or.inl hprime⟩
    · exact ⟨hn, Or.inr (by omega)⟩
    · exact ⟨hn, Or.inr (by omega)⟩

private theorem sifted_step_disjoint (v p : ℕ) :
    Disjoint (siftedTerms v (p + 1)) (removed v p) := by
  rw [Finset.disjoint_left]
  intro n hn hr
  simp only [siftedTerms, removed, Finset.mem_filter] at hn hr
  rcases hn.2 with hprime | hf
  · exact hr.2.1 hprime
  · omega

private theorem removed_eq_image {v p : ℕ} (hp : p.Prime) :
    removed v p = (roughTail (v / p) p).image (p * ·) := by
  ext n
  simp only [removed, roughTail, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
  constructor
  · rintro ⟨⟨hn₂, hnv⟩, hnprime, hmin⟩
    have hpdiv : p ∣ n := hmin ▸ Nat.minFac_dvd n
    have hmul : p * (n / p) = n := Nat.mul_div_cancel' hpdiv
    have hlo : p ≤ n / p := by
      simpa only [hmin] using Nat.minFac_le_div (by omega) hnprime
    have hhi : n / p ≤ v / p := Nat.div_le_div_right hnv
    have hprime : (n / p).minFac.Prime := Nat.minFac_prime (by have := hp.two_le; omega)
    have hdiv : (n / p).minFac ∣ n := by
      have div_product := dvd_mul_of_dvd_right (Nat.minFac_dvd (n / p)) p
      rwa [hmul] at div_product
    have hrough : p ≤ (n / p).minFac := by
      simpa only [hmin] using Nat.minFac_le_of_dvd hprime.two_le hdiv
    exact ⟨n / p, ⟨⟨hlo, hhi⟩, hrough⟩, hmul⟩
  · rintro ⟨m, ⟨⟨hmlo, hmhi⟩, hmmin⟩, rfl⟩
    have hm₂ := hp.two_le.trans hmlo
    have hn₂ := hp.two_le.trans (Nat.le_mul_of_pos_right p (by omega : 0 < m))
    have hnv : p * m ≤ v := by
      simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le hp.pos).mp hmhi
    have hnprime := Nat.not_prime_mul hp.ne_one (by omega : m ≠ 1)
    have hminprime : (p * m).minFac.Prime := Nat.minFac_prime (by omega)
    have hmin : (p * m).minFac = p := by
      apply le_antisymm (Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p m))
      rcases hminprime.dvd_mul.mp (Nat.minFac_dvd (p * m)) with hpdiv | hmdiv
      · rw [(Nat.prime_dvd_prime_iff_eq hminprime hp).mp hpdiv]
      · exact hmmin.trans (Nat.minFac_le_of_dvd hminprime.two_le hmdiv)
    exact ⟨⟨hn₂, hnv⟩, hnprime, hmin⟩

private theorem quotient_partition {p x : ℕ} (hp : 2 ≤ p) (hx : p ≤ x) :
    siftedTerms x p = siftedTerms (p - 1) p ∪ roughTail x p := by
  ext n
  simp only [siftedTerms, roughTail, Finset.mem_filter, Finset.mem_union, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hn₂, hnx⟩, heligible⟩
    by_cases hnp : n < p
    · exact Or.inl ⟨⟨hn₂, by omega⟩, heligible⟩
    · have hpn : p ≤ n := by omega
      refine Or.inr ⟨⟨hpn, hnx⟩, ?_⟩
      rcases heligible with hprime | hmin
      · rwa [hprime.minFac_eq]
      · exact hmin
  · rintro (⟨⟨hn₂, hnlo⟩, h⟩ | ⟨⟨hnlo, hnhi⟩, hm⟩)
    · exact ⟨⟨hn₂, by omega⟩, h⟩
    · exact ⟨⟨hp.trans hnlo, hnhi⟩, Or.inr hm⟩

private theorem quotient_partition_disjoint (p x : ℕ) :
    Disjoint (siftedTerms (p - 1) p) (roughTail x p) := by
  rw [Finset.disjoint_left]
  intro n hleft hright
  simp only [siftedTerms, roughTail, Finset.mem_filter, Finset.mem_Icc] at hleft hright
  obtain ⟨⟨h₂, hlow⟩, _⟩ := hleft
  obtain ⟨⟨hhigh, _⟩, _⟩ := hright
  omega

/-- Advancing over a prime removes exactly the composites with that least
prime factor. The theorem is in additive form to account for both natural
subtractions in the algorithm. -/
theorem S_step_add {v p : ℕ} (hp : p.Prime) (hvp : p * p ≤ v) :
    S v p = S v (p + 1) + p * (S (v / p) p - S (p - 1) p) := by
  have quotient := (Nat.le_div_iff_mul_le hp.pos).mpr hvp
  have tail : S (v / p) p = S (p - 1) p + ∑ n ∈ roughTail (v / p) p, n := by
    unfold S
    rw [quotient_partition hp.two_le quotient, Finset.sum_union (quotient_partition_disjoint _ _)]
  have removed_sum : (∑ n ∈ removed v p, n) = p * (∑ n ∈ roughTail (v / p) p, n) := by
    rw [removed_eq_image hp, Finset.sum_image, Finset.mul_sum]
    intro a _ b _ equality
    exact Nat.eq_of_mul_eq_mul_left hp.pos equality
  have step : S v p = S v (p + 1) + ∑ n ∈ removed v p, n := by
    unfold S
    rw [sifted_step_partition, Finset.sum_union (sifted_step_disjoint _ _)]
  rw [step, removed_sum, tail, Nat.add_sub_cancel_left]

/-- The weighted Legendre/Lucy update on a quotient table. -/
theorem S_step {v p : ℕ} (hp : p.Prime) (hvp : p * p ≤ v) :
    S v (p + 1) = S v p - p * (S (v / p) p - S (p - 1) p) := by
  rw [S_step_add hp hvp, Nat.add_sub_cancel]

/-- Nonprime levels can be skipped. Every removed composite has a prime
as its least factor. -/
theorem S_step_of_not_prime {v p : ℕ} (hp : ¬ p.Prime) : S v (p + 1) = S v p := by
  have empty : removed v p = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro n hn
    simp only [removed, Finset.mem_filter, Finset.mem_Icc] at hn
    apply hp
    exact hn.2.2 ▸ Nat.minFac_prime (by have := hn.1.1; omega)
  have partition := sifted_step_partition v p
  rw [empty, Finset.union_empty] at partition
  unfold S
  rw [partition]

/-- Initial state before the first prime level. -/
theorem S_initial (v : ℕ) : S v 2 = ∑ n ∈ Finset.Icc 2 v, n := by
  unfold S siftedTerms
  rw [Finset.filter_true_of_mem]
  intro n hn
  exact Or.inr (Nat.minFac_prime (by have := (Finset.mem_Icc.mp hn).1; omega)).two_le

/-- The initial table value used in the computation, for positive keys. -/
theorem S_initial_formula {v : ℕ} (hv : 1 ≤ v) :
    S v 2 = v * (v + 1) / 2 - 1 := by
  have range_set : Finset.range (v + 1) = insert 0 (insert 1 (Finset.Icc 2 v)) := by
    ext n
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have total : (∑ n ∈ Finset.range (v + 1), n) = 1 + S v 2 := by
    rw [range_set, Finset.sum_insert, Finset.sum_insert, S_initial]
    · omega
    · simp [Finset.mem_Icc]
    · simp [Finset.mem_Icc]
  rw [Finset.sum_range_id] at total
  simpa only [Nat.add_sub_cancel, Nat.add_sub_cancel_left, Nat.mul_comm v (v + 1)] using
    (congrArg (fun n : ℕ => n - 1) total).symm

/-- After the last possible least factor of a composite, the surviving
terms give the ordinary prime sum. -/
theorem S_terminal {v p : ℕ} (stop : v < p * p) :
    S v p = ∑ n ∈ v.primesLE, n := by
  unfold S
  congr 1
  ext n
  simp only [siftedTerms, Finset.mem_filter, Finset.mem_Icc, Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨hn₂, hnv⟩, hprime | hmin⟩
    · exact ⟨hnv, hprime⟩
    · refine ⟨hnv, ?_⟩
      by_contra not_prime
      have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) not_prime
      have hmul := Nat.mul_le_mul hmin hmin
      rw [pow_two] at hsq
      omega
  · rintro ⟨hnv, hprime⟩
    exact ⟨⟨hprime.two_le, hnv⟩, Or.inl hprime⟩

/-- Keys below the square of the current level need no update. -/
theorem S_step_of_lt_square {v p : ℕ} (hv : v < p * p) : S v (p + 1) = S v p := by
  have larger := hv.trans (Nat.mul_self_lt_mul_self (Nat.lt_succ_self p))
  rw [S_terminal larger, S_terminal hv]

/-- The first difference of two adjacent small keys identifies a prime
level in the weighted table. -/
theorem S_detect_prime {p : ℕ} (hp : 2 ≤ p) :
    S p p = S (p - 1) p + if p.Prime then p else 0 := by
  have psquare : p < p * p := Nat.lt_mul_self_iff.mpr (by omega)
  have prev_square := (Nat.sub_le p 1).trans_lt psquare
  have pre : p - 1 + 1 = p := Nat.sub_add_cancel (by omega)
  have prime_split : p.primesLE = if p.Prime then insert p ((p - 1).primesLE)
      else (p - 1).primesLE := by
    simpa only [pre] using Nat.primesLE_succ (p - 1)
  have outside : p ∉ (p - 1).primesLE := by
    simpa only [pre] using Nat.notMem_primesLE (p - 1)
  rw [S_terminal psquare, S_terminal prev_square, prime_split]
  split <;> simp [Finset.sum_insert outside, Nat.add_comm]

/-- The quotient table stores small keys and the quotients with small
denominators. The cutoff is usually the integer square root. -/
def tableKeys (n r : ℕ) : Finset ℕ :=
  Finset.Icc 1 r ∪ (Finset.Icc 1 r).image (n / ·)

theorem tableKeys_card {n r : ℕ} : (tableKeys n r).card ≤ 2 * r := by
  let small := Finset.Icc 1 r
  have small_card : small.card = r := by simp [small]
  have image_card : (small.image (n / ·)).card ≤ small.card := Finset.card_image_le
  calc
    (tableKeys n r).card ≤ small.card + (small.image (n / ·)).card :=
      Finset.card_union_le _ _
    _ ≤ 2 * r := by omega

/-- All positive quotients read by an update are table keys. -/
theorem quotient_mem_tableKeys {n r v p : ℕ}
    (square_bound : n < (r + 1) * (r + 1)) (hv : v ∈ tableKeys n r)
    (hp : 0 < p) (vp : p ≤ v) : v / p ∈ tableKeys n r := by
  have positive : 0 < v / p := Nat.div_pos vp hp
  simp only [tableKeys, Finset.mem_union, Finset.mem_Icc, Finset.mem_image] at hv ⊢
  rcases hv with ⟨_, hsmall⟩ | ⟨d, ⟨hlo, _⟩, rfl⟩
  · exact Or.inl ⟨positive, (Nat.div_le_self _ _).trans hsmall⟩
  · rw [Nat.div_div_eq_div_mul] at positive ⊢
    have denominator : 0 < d * p := Nat.mul_pos hlo hp
    by_cases hsmall : d * p ≤ r
    · exact Or.inr ⟨d * p, ⟨denominator, hsmall⟩, rfl⟩
    · refine Or.inl ⟨positive, ?_⟩
      by_contra too_big
      have hl := (Nat.le_div_iff_mul_le denominator).mp (by omega : r + 1 ≤ n / (d * p))
      have hs := Nat.mul_le_mul_left (r + 1) (by omega : r + 1 ≤ d * p)
      omega

#print axioms S_initial
#print axioms S_initial_formula
#print axioms S_step_add
#print axioms S_step
#print axioms S_step_of_not_prime
#print axioms S_terminal
#print axioms S_step_of_lt_square
#print axioms S_detect_prime
#print axioms tableKeys_card
#print axioms quotient_mem_tableKeys

end OMA.S_mo_212985.LegendreSieve
