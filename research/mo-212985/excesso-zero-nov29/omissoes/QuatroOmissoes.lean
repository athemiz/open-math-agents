import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.Prime.Basic
import Lean.Elab.Tactic.Omega

namespace QuatroOmissoes

open scoped BigOperators

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def isPrime (n : ℕ) : Prop := 2 ≤ n ∧ n.minFac = n

private instance (n : ℕ) : Decidable (isPrime n) :=
  inferInstanceAs (Decidable (2 ≤ n ∧ n.minFac = n))

private theorem prime_iff (n : ℕ) : n.Prime ↔ isPrime n :=
  Nat.prime_def_minFac

/-- Inclusive prime mass. The recursion uses the least-factor primality test. -/
def primeSum : ℕ → ℕ
  | 0 => 0
  | n + 1 => primeSum n + if isPrime (n + 1) then n + 1 else 0

def primesThrough (n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter Nat.Prime

@[simp] theorem mem_primesThrough {n r : ℕ} :
    r ∈ primesThrough n ↔ r ≤ n ∧ r.Prime := by
  simp only [primesThrough, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]

theorem primeSum_eq_sum (n : ℕ) : primeSum n = ∑ r ∈ primesThrough n, r := by
  induction n with
  | zero =>
    have hzero : primesThrough 0 = ∅ := by
      ext r
      simp only [mem_primesThrough, Finset.notMem_empty, iff_false]
      rintro ⟨hr, hp⟩
      have := hp.two_le
      omega
    simp [primeSum, hzero]
  | succ n ih =>
    have hn : n + 1 ∉ (Finset.range (n + 1)).filter Nat.Prime := by simp
    unfold primesThrough at ih ⊢
    rw [primeSum, ih, Finset.range_add_one (n := n + 1), Finset.filter_insert]
    by_cases hp : (n + 1).Prime
    · rw [if_pos hp, if_pos ((prime_iff _).mp hp), Finset.sum_insert hn, add_comm]
    · rw [if_neg hp, if_neg ((prime_iff _).not.mp hp), add_zero]

theorem primeSum_mono : Monotone primeSum := by
  apply monotone_nat_of_le_succ
  intro n
  rw [primeSum]
  exact Nat.le_add_right _ _

def Representation (B Y q : ℕ) (D : Finset ℕ) : Prop :=
  q.Prime ∧ (∀ r ∈ D, r.Prime ∧ B < r ∧ r < q) ∧ Y + (∑ r ∈ D, r) = primeSum q

def successors (p q : ℕ) : Finset ℕ :=
  primesThrough q \ primesThrough p

@[simp] theorem mem_successors {p q r : ℕ} :
    r ∈ successors p q ↔ p < r ∧ r ≤ q ∧ r.Prime := by
  simp only [successors, Finset.mem_sdiff, mem_primesThrough]
  constructor
  · rintro ⟨⟨hrq, hp⟩, hn⟩
    exact ⟨lt_of_not_ge (fun hrp => hn ⟨hrp, hp⟩), hrq, hp⟩
  · rintro ⟨hrp, hrq, hp⟩
    exact ⟨⟨hrq, hp⟩, fun h => hrp.not_ge h.1⟩

/-- The index of a later retained cutoff is strictly smaller than the number of omissions. -/
theorem successors_card_lt {B Y p q : ℕ} {D : Finset ℕ} (hp : Y ≤ primeSum p)
    (hpq : p < q) (rep : Representation B Y q D) : (successors p q).card < D.card := by
  obtain ⟨hq, hD, hsum⟩ := rep
  let S := successors p q
  have hsub : primesThrough p ⊆ primesThrough q := by
    intro r hr
    simp only [mem_primesThrough] at hr ⊢
    exact ⟨hr.1.trans hpq.le, hr.2⟩
  have hsplit : (∑ r ∈ S, r) + primeSum p = primeSum q := by
    rw [primeSum_eq_sum p, primeSum_eq_sum q]
    exact Finset.sum_sdiff hsub
  have hDmass : (∑ r ∈ S, r) ≤ ∑ r ∈ D, r := by omega
  have hsmall : ∀ r ∈ D \ S, r ≤ p := by
    intro r hr
    obtain ⟨hd, hs⟩ := Finset.mem_sdiff.mp hr
    by_contra! hh
    exact hs (mem_successors.mpr ⟨hh, (hD r hd).2.2.le, (hD r hd).1⟩)
  have hlarge : ∀ r ∈ S \ D, p < r :=
    fun r hr => (mem_successors.mp (Finset.mem_sdiff.mp hr).1).1
  have hne : (S \ D).Nonempty := ⟨q, Finset.mem_sdiff.mpr
    ⟨mem_successors.mpr ⟨hpq, le_rfl, hq⟩, fun hd => (hD q hd).2.2.false⟩⟩
  by_contra! hcards
  have hk : (D \ S).card ≤ (S \ D).card :=
    Finset.card_sdiff_le_card_sdiff_iff.mpr hcards
  have hl : (∑ r ∈ D \ S, r) ≤ (D \ S).card * p := by
    simpa using Finset.sum_le_sum (s := D \ S) (f := id) (g := fun _ => p) hsmall
  have hu : (S \ D).card * p < ∑ r ∈ S \ D, r := by
    simpa using Finset.sum_lt_sum_of_nonempty hne hlarge
  have hstrict := lt_of_le_of_lt (hl.trans (Nat.mul_le_mul_right p hk)) hu
  have hd := Finset.sum_inter_add_sum_sdiff D S id
  have hs := Finset.sum_inter_add_sum_sdiff S D id
  rw [Finset.inter_comm S D] at hs
  simp only [id_eq] at hd hs
  omega

/-- The same index bound holds at the first cutoff when omissions are nonempty. -/
theorem successor_index_lt {B Y p q : ℕ} {D : Finset ℕ} (hp : Y ≤ primeSum p)
    (hpq : p ≤ q) (rep : Representation B Y q D) (hne : D.Nonempty) :
    (successors p q).card < D.card := by
  rcases hpq.lt_or_eq with h | rfl
  · exact successors_card_lt hp h rep
  · simpa [successors] using Finset.card_pos.mpr hne

private theorem sum_mod_two_eq_card {D : Finset ℕ} {B Y q : ℕ} (hB : 2 ≤ B)
    (rep : Representation B Y q D) : (∑ r ∈ D, r) % 2 = D.card % 2 := by
  have h : ∀ r ∈ D, r % 2 = 1 := by
    intro r hr
    obtain ⟨hp, hl, _⟩ := rep.2.1 r hr
    exact hp.eq_two_or_odd.resolve_left (by omega)
  rw [Finset.sum_nat_mod]
  have hc : (∑ r ∈ D, r % 2) = ∑ _r ∈ D, 1 := Finset.sum_congr rfl h
  rw [hc]
  simp

private theorem mass_ge_card {D : Finset ℕ} {B Y q : ℕ}
    (rep : Representation B Y q D) : D.card * (B + 1) ≤ ∑ r ∈ D, r := by
  have h : ∀ r ∈ D, B + 1 ≤ r := fun r hr => (rep.2.1 r hr).2.1
  simpa using Finset.sum_le_sum (s := D) (f := fun _ => B + 1) (g := id) h

private theorem s989 : primeSum 989 = 74139 := by decide +kernel
private theorem s2466 : primeSum 2466 = 413395 := by decide +kernel
private theorem s2467 : primeSum 2467 = 415862 := by decide +kernel
private theorem s2473 : primeSum 2473 = 418335 := by decide +kernel
private theorem s2477 : primeSum 2477 = 420812 := by decide +kernel

private theorem p2467 : Nat.Prime 2467 := (prime_iff _).mpr (by decide +kernel)
private theorem p2473 : Nat.Prime 2473 := (prime_iff _).mpr (by decide +kernel)
private theorem p2477 : Nat.Prime 2477 := (prime_iff _).mpr (by decide +kernel)

/-- The lower triangular value and its canonical first prime cutoff. -/
theorem genuine_inputs :
    911 * (911 + 1) / 2 = 415416 ∧
    989 * (989 + 1) / 2 - primeSum 989 = 415416 ∧
    ¬ Nat.Prime 989 ∧ Nat.Prime 2467 ∧
    primeSum 2466 < 415416 ∧ 415416 ≤ primeSum 2467 := by
  rw [s989, s2466, s2467]
  exact ⟨by decide, by decide, (prime_iff _).not.mpr (by decide +kernel), p2467,
    by decide, by decide⟩

/-- Four omissions at the next-to-next prime cutoff do realize the value. -/
theorem four_omissions :
    ∃ D : Finset ℕ, D.card = 4 ∧ Representation 989 415416 2477 D := by
  let D : Finset ℕ := {1279, 1327, 1361, 1429}
  refine ⟨D, by decide +kernel, p2477, ?_, ?_⟩
  · intro r hr
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl <;>
      exact ⟨(prime_iff _).mpr (by decide +kernel), by decide, by decide⟩
  · rw [s2477]
    decide +kernel

private theorem cutoff_options {q : ℕ} (h0 : 2467 ≤ q) (h1 : q ≤ 2477) (hp : q.Prime) :
    q = 2467 ∨ q = 2473 ∨ q = 2477 := by
  have tested : ∀ i : Fin 11, isPrime (2467 + i.val) → i.val = 0 ∨ i.val = 6 ∨ i.val = 10 := by
    decide +kernel
  let i : Fin 11 := ⟨q - 2467, by omega⟩
  have hqi : 2467 + i.val = q := by dsimp [i]; omega
  have hi := tested i (by simpa only [hqi] using (prime_iff q).mp hp)
  omega

/-- The next two primes after the first cutoff are precisely 2473 and 2477. -/
theorem first_two_successors : successors 2467 2477 = {2473, 2477} := by
  ext r
  simp only [mem_successors, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    exact (cutoff_options h.1.le h.2.1 h.2.2).resolve_left h.1.ne'
  · rintro (rfl | rfl)
    · exact ⟨by decide, by decide, p2473⟩
    · exact ⟨by decide, by decide, p2477⟩

private theorem card_ge_one {q : ℕ} (h : 2473 ≤ q) :
    1 ≤ (successors 2467 q).card := by
  have hsub : ({2473} : Finset ℕ) ⊆ successors 2467 q := by
    simp [Finset.singleton_subset_iff, h, p2473]
  simpa using Finset.card_le_card hsub

private theorem card_ge_two {q : ℕ} (h : 2477 ≤ q) :
    2 ≤ (successors 2467 q).card := by
  have hsub : ({2473, 2477} : Finset ℕ) ⊆ successors 2467 q := by
    simp [Finset.insert_subset_iff, Finset.singleton_subset_iff, h, (by omega : 2473 ≤ q),
      p2473, p2477]
  simpa using Finset.card_le_card hsub

private theorem card_ge_three {q : ℕ} (h : 2477 < q) (hp : q.Prime) :
    3 ≤ (successors 2467 q).card := by
  have h6 : 2467 < q := by omega
  have hn : q ≠ 2473 := by omega
  have hn' : q ≠ 2477 := by omega
  have hsub : ({q, 2473, 2477} : Finset ℕ) ⊆ successors 2467 q := by
    simp [Finset.insert_subset_iff, Finset.singleton_subset_iff, h6, h.le,
      (by omega : 2473 ≤ q), hp, p2473, p2477]
  simpa [hn, hn'] using Finset.card_le_card hsub

/-- The lower bound applies to every prime terminal cutoff. -/
theorem at_least_four_omissions {q : ℕ} {D : Finset ℕ} (rep : Representation 989 415416 q D) :
    4 ≤ D.card := by
  have hsum := rep.2.2
  have hmass := mass_ge_card rep
  have hparity := sum_mod_two_eq_card (by decide) rep
  have h0 : 2467 ≤ q := by
    by_contra! ht
    have hm := primeSum_mono (show q ≤ 2466 by omega)
    rw [s2466] at hm
    omega
  have hfirst : 415416 ≤ primeSum 2467 := genuine_inputs.2.2.2.2.2
  by_contra! hm
  have h1 : q ≤ 2477 := by
    by_contra! ht
    have hc := successors_card_lt hfirst (show 2467 < q by omega) rep
    have hj := card_ge_three ht rep.1
    omega
  rcases cutoff_options h0 h1 rep.1 with rfl | rfl | rfl
  · rw [s2467] at hsum
    have he : D.card ≠ 0 := by
      intro hh
      simp [Finset.card_eq_zero.mp hh] at hsum
    omega
  · rw [s2473] at hsum
    have hc := successors_card_lt hfirst (by decide : 2467 < 2473) rep
    have hj := card_ge_one (le_refl 2473)
    omega
  · rw [s2477] at hsum
    have hc := successors_card_lt hfirst (by decide : 2467 < 2477) rep
    have hj := card_ge_two (le_refl 2477)
    omega

end QuatroOmissoes

#print axioms QuatroOmissoes.genuine_inputs
#print axioms QuatroOmissoes.successor_index_lt
#print axioms QuatroOmissoes.first_two_successors
#print axioms QuatroOmissoes.four_omissions
#print axioms QuatroOmissoes.at_least_four_omissions
