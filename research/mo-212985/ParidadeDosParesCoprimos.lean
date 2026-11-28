import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Factorization.PrimePow

namespace OMA.S_mo_212985.TerminalParity

open scoped BigOperators

/-- Ordered factorizations of `n` with coprime factors. -/
def coprimeFactorPairs (n : ℕ) : Finset (ℕ × ℕ) :=
  n.divisorsAntidiagonal.filter (fun ab => ab.1.Coprime ab.2)

/-- Each unordered factorization is represented by its increasing ordering. -/
def increasingCoprimeFactorPairs (n : ℕ) : Finset (ℕ × ℕ) :=
  (coprimeFactorPairs n).filter (fun ab => ab.1 < ab.2)

theorem mem_coprimeFactorPairs {n : ℕ} {ab : ℕ × ℕ} :
    ab ∈ coprimeFactorPairs n ↔ (ab.1 * ab.2 = n ∧ n ≠ 0) ∧ ab.1.Coprime ab.2 := by
  simp [coprimeFactorPairs, Nat.mem_divisorsAntidiagonal]

theorem mem_increasingCoprimeFactorPairs {n : ℕ} (hn : n ≠ 0) {a b : ℕ} :
    (a, b) ∈ increasingCoprimeFactorPairs n ↔ a * b = n ∧ a.Coprime b ∧ a < b := by
  simp [increasingCoprimeFactorPairs, mem_coprimeFactorPairs, hn, and_assoc]

private def factorPart (n : ℕ) (s : Finset ℕ) : ℕ :=
  ∏ p ∈ s, p ^ n.factorization p

private theorem factorPart_ne_zero {n : ℕ} {s : Finset ℕ} (hs : s ⊆ n.primeFactors) :
    factorPart n s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hs hp)).ne_zero

private theorem primeFactors_factorPart {n : ℕ} {s : Finset ℕ} (hs : s ⊆ n.primeFactors) :
    (factorPart n s).primeFactors = s := by
  induction s using Finset.induction_on with
  | empty => simp [factorPart]
  | @insert p s hp ih =>
    have hsub : s ⊆ n.primeFactors := fun _ h => hs (Finset.mem_insert_of_mem h)
    have hp' := hs (Finset.mem_insert_self p s)
    have hprime := Nat.prime_of_mem_primeFactors hp'
    have hexp : n.factorization p ≠ 0 := by
      rwa [← Finsupp.mem_support_iff, Nat.support_factorization]
    rw [factorPart, Finset.prod_insert hp]
    change (p ^ n.factorization p * factorPart n s).primeFactors = insert p s
    rw [Nat.primeFactors_mul (pow_ne_zero _ hprime.ne_zero) (factorPart_ne_zero hsub),
      Nat.primeFactors_prime_pow hexp hprime, ih hsub]
    simp

private theorem factorPart_of_coprime {n a b : ℕ} (hab : a.Coprime b) (heq : a * b = n)
    (ha : a ≠ 0) (hb : b ≠ 0) : factorPart n a.primeFactors = a := by
  calc
    factorPart n a.primeFactors = ∏ p ∈ a.primeFactors, p ^ a.factorization p := by
      unfold factorPart
      apply Finset.prod_congr rfl
      intro p hp
      have hnot : ¬p ∣ b := by
        intro hpb
        have hprime := Nat.prime_of_mem_primeFactors hp
        exact (Finset.disjoint_left.mp hab.disjoint_primeFactors) hp
          (Nat.mem_primeFactors.mpr ⟨hprime, hpb, hb⟩)
      rw [← heq, Nat.factorization_mul_apply_of_coprime hab,
        Nat.factorization_eq_zero_of_not_dvd hnot, add_zero]
    _ = a := (Nat.prod_primeFactors_pow_factorization ha).symm

/-- An ordered coprime factorization chooses which prime powers go into its first factor. -/
theorem card_coprimeFactorPairs {n : ℕ} (hn : n ≠ 0) :
    (coprimeFactorPairs n).card = 2 ^ n.primeFactors.card := by
  let forward (s : Finset ℕ) := (factorPart n s, factorPart n (n.primeFactors \ s))
  let backward (ab : ℕ × ℕ) := ab.1.primeFactors
  have hcard : n.primeFactors.powerset.card = (coprimeFactorPairs n).card := by
    refine Finset.card_nbij' forward backward ?_ ?_ ?_ ?_
    · intro s hs
      have hsub := Finset.mem_powerset.mp hs
      have hcompl : n.primeFactors \ s ⊆ n.primeFactors := Finset.sdiff_subset
      apply mem_coprimeFactorPairs.mpr
      change ((factorPart n s * factorPart n (n.primeFactors \ s) = n) ∧ n ≠ 0) ∧ _
      refine ⟨⟨?_, hn⟩, ?_⟩
      · rw [mul_comm]
        simpa only [factorPart] using
          (Finset.prod_sdiff (f := fun p => p ^ n.factorization p) hsub).trans
            (Nat.prod_primeFactors_pow_factorization hn).symm
      · change (factorPart n s).Coprime (factorPart n (n.primeFactors \ s))
        rw [← Nat.disjoint_primeFactors (factorPart_ne_zero hsub) (factorPart_ne_zero hcompl),
          primeFactors_factorPart hsub, primeFactors_factorPart hcompl]
        exact Finset.disjoint_left.mpr fun p hp hq => (Finset.mem_sdiff.mp hq).2 hp
    · intro ab hab
      obtain ⟨⟨heq, _⟩, _⟩ := mem_coprimeFactorPairs.mp hab
      apply Finset.mem_powerset.mpr
      unfold backward
      exact Nat.primeFactors_mono (heq ▸ dvd_mul_right ab.1 ab.2) hn
    · intro s hs
      exact primeFactors_factorPart (Finset.mem_powerset.mp hs)
    · intro ab hab
      obtain ⟨⟨heq, _⟩, hc⟩ := mem_coprimeFactorPairs.mp hab
      have hmul : ab.1 * ab.2 ≠ 0 := heq ▸ hn
      have ha : ab.1 ≠ 0 := (mul_ne_zero_iff.mp hmul).1
      have hb : ab.2 ≠ 0 := (mul_ne_zero_iff.mp hmul).2
      have hcompl : n.primeFactors \ ab.1.primeFactors = ab.2.primeFactors := by
        rw [← heq, hc.primeFactors_mul, Finset.union_sdiff_cancel_left hc.disjoint_primeFactors]
      apply Prod.ext
      · exact factorPart_of_coprime hc heq ha hb
      · change factorPart n (n.primeFactors \ ab.1.primeFactors) = ab.2
        rw [hcompl]
        exact factorPart_of_coprime hc.symm ((mul_comm _ _).trans heq) hb ha
  rw [← hcard, Finset.card_powerset]

private theorem swap_coprimeFactorPairs {n : ℕ} {ab : ℕ × ℕ}
    (hab : ab ∈ coprimeFactorPairs n) : ab.swap ∈ coprimeFactorPairs n := by
  obtain ⟨⟨heq, hn⟩, hc⟩ := mem_coprimeFactorPairs.mp hab
  exact mem_coprimeFactorPairs.mpr ⟨⟨(mul_comm _ _).trans heq, hn⟩, hc.symm⟩

private theorem coprimeFactorPairs_ne {n : ℕ} (hn : 1 < n) {ab : ℕ × ℕ}
    (hab : ab ∈ coprimeFactorPairs n) : ab.1 ≠ ab.2 := by
  obtain ⟨⟨heq, _⟩, hc⟩ := mem_coprimeFactorPairs.mp hab
  intro haa
  have h₁ : ab.1 = 1 := by
    rw [← haa] at hc
    simpa using hc
  have h₂ : ab.2 = 1 := haa.symm.trans h₁
  rw [h₁, h₂] at heq
  simp at heq
  omega

private theorem card_coprimeFactorPairs_twice {n : ℕ} (hn : 1 < n) :
    (coprimeFactorPairs n).card = 2 * (increasingCoprimeFactorPairs n).card := by
  let ordered := coprimeFactorPairs n
  have hsplit := Finset.card_filter_add_card_filter_not (s := ordered) (fun ab => ab.1 < ab.2)
  have hswap : (ordered.filter (fun ab => ab.1 < ab.2)).card =
      (ordered.filter (fun ab => ¬ab.1 < ab.2)).card := by
    refine Finset.card_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_
    · intro ab hab
      obtain ⟨hp, hlt⟩ := Finset.mem_filter.mp hab
      exact Finset.mem_filter.mpr ⟨swap_coprimeFactorPairs hp, Nat.not_lt_of_ge hlt.le⟩
    · intro ab hab
      obtain ⟨hp, hle⟩ := Finset.mem_filter.mp hab
      have hne := coprimeFactorPairs_ne hn hp
      exact Finset.mem_filter.mpr ⟨swap_coprimeFactorPairs hp, by change ab.2 < ab.1; omega⟩
    · intro ab _
      exact Prod.swap_swap ab
    · intro ab _
      exact Prod.swap_swap ab
  change ordered.card = 2 * (ordered.filter (fun ab => ab.1 < ab.2)).card
  omega

/-- The number of factorizations `a * b = n` with `a < b` and `a.Coprime b`. -/
theorem card_increasingCoprimeFactorPairs {n : ℕ} (hn : 1 < n) :
    (increasingCoprimeFactorPairs n).card = 2 ^ (n.primeFactors.card - 1) := by
  have hcount := card_coprimeFactorPairs_twice hn
  rw [card_coprimeFactorPairs (by omega : n ≠ 0)] at hcount
  have hpos : 0 < n.primeFactors.card := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hn)
  have hexp : n.primeFactors.card = (n.primeFactors.card - 1) + 1 := by omega
  conv at hcount => lhs; rw [hexp, pow_succ]
  omega

/-- The unordered coprime factor count is odd precisely at positive prime powers. -/
theorem odd_card_increasingCoprimeFactorPairs_iff {n : ℕ} (hn : 1 < n) :
    Odd (increasingCoprimeFactorPairs n).card ↔ IsPrimePow n := by
  rw [card_increasingCoprimeFactorPairs hn, isPrimePow_iff_card_primeFactors_eq_one]
  have hpos : 0 < n.primeFactors.card := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hn)
  rw [← not_iff_not, Nat.not_odd_iff_even, Nat.even_pow]
  constructor
  · intro h
    omega
  · intro h
    exact ⟨by decide, by omega⟩

end OMA.S_mo_212985.TerminalParity

#print axioms OMA.S_mo_212985.TerminalParity.card_increasingCoprimeFactorPairs
#print axioms OMA.S_mo_212985.TerminalParity.odd_card_increasingCoprimeFactorPairs_iff
