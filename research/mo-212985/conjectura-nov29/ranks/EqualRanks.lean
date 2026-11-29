import BaseDaProva

/-! Equal numbers of terms in the official prime and nonprime sums. -/

namespace OMA.S_mo_212985.EqualRanks

open scoped BigOperators

private def positiveNonprime (n : ℕ) : Prop := 0 < n ∧ ¬ n.Prime

private instance : DecidablePred positiveNonprime :=
  fun n => inferInstanceAs (Decidable (0 < n ∧ ¬ n.Prime))

private theorem primes_infinite : (Set.ofPred Nat.Prime).Infinite :=
  Set.infinite_of_not_bddAbove Nat.not_bddAbove_setOfPred_prime

private theorem nonprime_even (n : ℕ) (hn : 2 ≤ n) : positiveNonprime (2 * n) := by
  refine ⟨by omega, fun hp => ?_⟩
  rcases hp.eq_two_or_odd with h | h <;> omega

private theorem nonprimes_infinite : (Set.ofPred positiveNonprime).Infinite := by
  apply Set.infinite_of_not_bddAbove
  rw [not_bddAbove_iff]
  intro n
  exact ⟨2 * (n + 2), nonprime_even (n + 2) (by omega), by omega⟩

private def evenBound : ℕ → ℕ
  | 0 => 1
  | n + 1 => 2 * (n + 2)

private theorem evenBound_nonprime (n : ℕ) : positiveNonprime (evenBound n) := by
  cases n with
  | zero => decide
  | succ n => exact nonprime_even (n + 2) (by omega)

private theorem evenBound_strictMono : StrictMono evenBound := by
  apply strictMono_nat_of_lt_succ
  intro n
  cases n <;> simp only [evenBound] <;> omega

private theorem nth_nonprime_bound (n : ℕ) : Nat.nth positiveNonprime n ≤ 2 * (n + 1) := by
  have bound : Nat.nth positiveNonprime n ≤ evenBound n :=
    Nat.nth_le_of_strictMonoOn_of_mapsTo (p := positiveNonprime) evenBound
      (fun k _ => evenBound_nonprime k) (evenBound_strictMono.strictMonoOn _)
  cases n <;> simp only [evenBound] at bound <;> omega

private theorem nth_prime_bound (n : ℕ) (hn : 4 ≤ n) : 2 * (n + 1) < Nat.nth Nat.Prime n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : 4 ≤ n
    · have h₁ := ih h
      have h₂ : Nat.nth Nat.Prime n < Nat.nth Nat.Prime (n + 1) :=
        Nat.nth_strictMono primes_infinite (by omega)
      have h₃ := (Nat.nth_mem_of_infinite primes_infinite n).eq_two_or_odd
      have h₄ := (Nat.nth_mem_of_infinite primes_infinite (n + 1)).eq_two_or_odd
      omega
    · have he : n + 1 = 4 := by omega
      rw [he, Nat.nth_prime_four_eq_eleven]
      decide

private theorem nth_nonprime_zero : Nat.nth positiveNonprime 0 = 1 := by
  have h : positiveNonprime 1 := by decide
  have hc : Nat.count positiveNonprime 1 = 0 := by decide
  simpa only [hc] using Nat.nth_count h

private theorem nth_nonprime_one : Nat.nth positiveNonprime 1 = 4 := by
  have h : positiveNonprime 4 := by decide
  have hc : Nat.count positiveNonprime 4 = 1 := by decide
  simpa only [hc] using Nat.nth_count h

private theorem nth_nonprime_two : Nat.nth positiveNonprime 2 = 6 := by
  have h : positiveNonprime 6 := by decide
  have hc : Nat.count positiveNonprime 6 = 2 := by decide
  simpa only [hc] using Nat.nth_count h

private theorem nth_nonprime_three : Nat.nth positiveNonprime 3 = 8 := by
  have h : positiveNonprime 8 := by decide
  have hc : Nat.count positiveNonprime 8 = 3 := by decide
  simpa only [hc] using Nat.nth_count h

private theorem nth_nonprime_four : Nat.nth positiveNonprime 4 = 9 := by
  have h : positiveNonprime 9 := by decide
  have hc : Nat.count positiveNonprime 9 = 4 := by decide
  simpa only [hc] using Nat.nth_count h

/-- Sum of the first n primes, with ranks counted from one. -/
noncomputable def primeRankSum (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range n, (Nat.nth Nat.Prime i : ℤ)

/-- Sum of the first n positive nonprimes. -/
noncomputable def nonprimeRankSum (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range n, (Nat.nth positiveNonprime i : ℤ)

private theorem small_rank_values :
    (primeRankSum 1 = 2 ∧ nonprimeRankSum 1 = 1) ∧
    (primeRankSum 2 = 5 ∧ nonprimeRankSum 2 = 5) ∧
    (primeRankSum 3 = 10 ∧ nonprimeRankSum 3 = 11) ∧
    (primeRankSum 4 = 17 ∧ nonprimeRankSum 4 = 19) ∧
    (primeRankSum 5 = 28 ∧ nonprimeRankSum 5 = 28) := by
  norm_num [primeRankSum, nonprimeRankSum, Finset.sum_range_succ, nth_nonprime_zero,
    nth_nonprime_one, nth_nonprime_two, nth_nonprime_three, nth_nonprime_four]

private theorem rank_sum_strict (n : ℕ) (hn : 6 ≤ n) :
    nonprimeRankSum n < primeRankSum n := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hn' : 4 ≤ n := by omega
    have hlt : (Nat.nth positiveNonprime n : ℤ) < (Nat.nth Nat.Prime n : ℤ) := by
      exact_mod_cast (nth_nonprime_bound n).trans_lt (nth_prime_bound n hn')
    have hh : nonprimeRankSum n ≤ primeRankSum n := by
      by_cases h : 6 ≤ n
      · exact (ih h).le
      · have he : n = 5 := by omega
        rw [he, small_rank_values.2.2.2.2.1, small_rank_values.2.2.2.2.2]
    unfold nonprimeRankSum primeRankSum at *
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    exact add_lt_add_of_le_of_lt hh hlt

private theorem nonprime_sum_mono : Monotone nonprimeRankSum := by
  apply monotone_nat_of_le_succ
  intro n
  simp only [nonprimeRankSum, Finset.sum_range_succ, le_add_iff_nonneg_right]
  positivity

private theorem prime_sum_pos (n : ℕ) (hn : 0 < n) : 0 < primeRankSum n := by
  cases n with
  | zero => omega
  | succ n =>
    rw [primeRankSum, Finset.sum_range_succ]
    apply add_pos_of_nonneg_of_pos
    · exact Finset.sum_nonneg fun _ _ => by positivity
    · exact_mod_cast (Nat.nth_mem_of_infinite primes_infinite n).pos

/-- The only positive equal ranks with equal sums are 2 and 5. -/
theorem equal_rank_iff (n : ℕ) (hn : 0 < n) :
    primeRankSum n = nonprimeRankSum n ↔ n = 2 ∨ n = 5 := by
  constructor
  · intro h
    have hs : n < 6 := by
      by_contra! hb
      exact (rank_sum_strict n hb).ne h.symm
    have hm : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · have hp := small_rank_values.1.1
      have hc := small_rank_values.1.2
      omega
    · exact Or.inl rfl
    · have hp := small_rank_values.2.2.1.1
      have hc := small_rank_values.2.2.1.2
      omega
    · have hp := small_rank_values.2.2.2.1.1
      have hc := small_rank_values.2.2.2.1.2
      omega
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact small_rank_values.2.1.1.trans small_rank_values.2.1.2.symm
    · exact small_rank_values.2.2.2.2.1.trans small_rank_values.2.2.2.2.2.symm

/-- Equal sums with no more nonprime terms occur only at the two equal ranks. -/
theorem nonprime_rank_le_iff {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (hji : j ≤ i) :
    primeRankSum i = nonprimeRankSum j ↔ i = j ∧ (i = 2 ∨ i = 5) := by
  constructor
  · intro h
    have hi5 : i ≤ 5 := by
      by_contra! hb
      exact ((nonprime_sum_mono hji).trans_lt (rank_sum_strict i (by omega))).ne h.symm
    have hj5 : j ≤ 5 := hji.trans hi5
    have ⟨⟨hp1, hc1⟩, ⟨hp2, hc2⟩, ⟨hp3, hc3⟩, ⟨hp4, hc4⟩, hp5, hc5⟩ :=
      small_rank_values
    interval_cases i <;> interval_cases j <;> omega
  · rintro ⟨rfl, h⟩
    exact (equal_rank_iff i hi).mpr h

private theorem nth_prefix_image (q : ℕ → Prop) [DecidablePred q]
    (hq : (Set.ofPred q).Infinite) (a : ℕ) (ha : ∀ n, q n → a ≤ n) (r : ℕ) :
    (Finset.range (r + 1)).image (fun k => (Nat.nth q k : ℤ)) =
      (Finset.Icc (a : ℤ) (Nat.nth q r : ℤ)).filter (fun z => q z.toNat) := by
  ext z
  simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨k, hk, rfl⟩
    have hm := Nat.nth_mem_of_infinite hq k
    refine ⟨⟨?_, ?_⟩, by simpa using hm⟩
    · exact_mod_cast ha _ hm
    · exact_mod_cast Nat.nth_monotone hq (by omega : k ≤ r)
  · rintro ⟨⟨hl, hu⟩, hz⟩
    have hn : 0 ≤ z := by omega
    have hle : z.toNat ≤ Nat.nth q r := by omega
    have hc := Nat.count_monotone q hle
    rw [Nat.count_nth_of_infinite hq] at hc
    refine ⟨Nat.count q z.toNat, by omega, ?_⟩
    rw [Nat.nth_count hz, Int.toNat_of_nonneg hn]

private theorem nth_prefix_sum_card (q : ℕ → Prop) [DecidablePred q]
    (hq : (Set.ofPred q).Infinite) (a : ℕ) (ha : ∀ n, q n → a ≤ n) (r : ℕ) :
    let s := (Finset.Icc (a : ℤ) (Nat.nth q r : ℤ)).filter (fun z => q z.toNat)
    s.card = r + 1 ∧ (∑ z ∈ s, z) = ∑ k ∈ Finset.range (r + 1), (Nat.nth q k : ℤ) := by
  dsimp only
  rw [← nth_prefix_image q hq a ha r]
  have hi : Function.Injective (fun k => (Nat.nth q k : ℤ)) := by
    intro a b hb
    apply Nat.nth_injective hq
    change (Nat.nth q a : ℤ) = (Nat.nth q b : ℤ) at hb
    exact_mod_cast hb
  exact ⟨by rw [Finset.card_image_of_injective _ hi, Finset.card_range],
    Finset.sum_image (fun _ _ _ _ h => hi h)⟩

private noncomputable def primeTerms (p : ℤ) := (Finset.Icc 2 p).filter (fun z => z.toNat.Prime)
private noncomputable def nonprimeTerms (b : ℤ) := (Finset.Icc 1 b).filter (fun z => ¬ z.toNat.Prime)

private theorem primeTerms_rank (p : ℤ) (hp : p.toNat.Prime) :
    ∃ n : ℕ, 0 < n ∧ (primeTerms p).card = n ∧ (∑ z ∈ primeTerms p, z) = primeRankSum n := by
  have hpos : 0 ≤ p := by
    have := hp.two_le
    omega
  have hcast : (Nat.nth Nat.Prime (Nat.count Nat.Prime p.toNat) : ℤ) = p := by
    rw [Nat.nth_count hp, Int.toNat_of_nonneg hpos]
  have hi := nth_prefix_sum_card Nat.Prime primes_infinite 2 (fun _ h => h.two_le)
    (Nat.count Nat.Prime p.toNat)
  change (primeTerms (Nat.nth Nat.Prime (Nat.count Nat.Prime p.toNat) : ℤ)).card = _ ∧
    (∑ z ∈ primeTerms (Nat.nth Nat.Prime (Nat.count Nat.Prime p.toNat) : ℤ), z) =
      primeRankSum _ at hi
  rw [hcast] at hi
  exact ⟨_, by omega, hi⟩

private theorem nonprimeTerms_rank (b : ℤ) (hb : ¬ b.toNat.Prime) (hpos : 0 < b) :
    ∃ n : ℕ, 0 < n ∧ (nonprimeTerms b).card = n ∧
      (∑ z ∈ nonprimeTerms b, z) = nonprimeRankSum n := by
  have hm : positiveNonprime b.toNat := ⟨by omega, hb⟩
  have hcast : (Nat.nth positiveNonprime (Nat.count positiveNonprime b.toNat) : ℤ) = b := by
    rw [Nat.nth_count hm, Int.toNat_of_nonneg (by omega)]
  have hi := nth_prefix_sum_card positiveNonprime nonprimes_infinite 1
    (fun _ h => h.1) (Nat.count positiveNonprime b.toNat)
  dsimp only at hi
  rw [hcast] at hi
  have he : (Finset.Icc 1 b).filter (fun z : ℤ => positiveNonprime z.toNat) =
      nonprimeTerms b := by
    unfold nonprimeTerms
    apply Finset.filter_congr
    intro z hz
    have hl := (Finset.mem_Icc.mp hz).1
    change (0 < z.toNat ∧ ¬ z.toNat.Prime) ↔ ¬ z.toNat.Prime
    exact ⟨And.right, fun hp => ⟨by omega, hp⟩⟩
  simp only [Nat.cast_one] at hi
  rw [he] at hi
  exact ⟨_, by omega, hi⟩

/-- Official prefix values with witnesses of equal rank. -/
def equalRankValues : Set ℤ :=
  {s | ∃ p b : ℤ, p.toNat.Prime ∧ ¬ b.toNat.Prime ∧
    (primeTerms p).card = (nonprimeTerms b).card ∧
    s = (∑ z ∈ primeTerms p, z) ∧ s = (∑ z ∈ nonprimeTerms b, z)}

theorem official_equal_rank_values : equalRankValues = {5, 28} := by
  ext s
  constructor
  · rintro ⟨p, b, hp, hb, hcard, hs, ht⟩
    rcases primeTerms_rank p hp with ⟨n, hn, hc, hsum⟩
    have hpos : 0 < b := by
      by_contra! hb0
      have hempty : nonprimeTerms b = ∅ := by
        exact Finset.eq_empty_iff_forall_notMem.mpr fun z hz => by
          have hzb := Finset.mem_Icc.mp (Finset.mem_filter.mp hz).1
          omega
      rw [hempty, Finset.card_empty, hc] at hcard
      omega
    rcases nonprimeTerms_rank b hb hpos with ⟨m, _, hd, hsum'⟩
    rw [hc, hd] at hcard
    subst m
    have he : primeRankSum n = nonprimeRankSum n := by rw [← hsum, ← hsum', ← hs, ← ht]
    rcases (equal_rank_iff n hn).mp he with rfl | rfl
    · have result : s = 5 := hs.trans (hsum.trans small_rank_values.2.1.1)
      simp [result]
    · have result : s = 28 := hs.trans (hsum.trans small_rank_values.2.2.2.2.1)
      simp [result]
  · intro h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with rfl | rfl
    · exact ⟨3, 4, by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨11, 9, by decide, by decide, by decide, by decide, by decide⟩

/-- Official common values with at most as many nonprime terms as prime terms. -/
def atMostRankValues : Set ℤ :=
  {s | ∃ p b : ℤ, p.toNat.Prime ∧ ¬ b.toNat.Prime ∧
    (nonprimeTerms b).card ≤ (primeTerms p).card ∧
    s = (∑ z ∈ primeTerms p, z) ∧ s = (∑ z ∈ nonprimeTerms b, z)}

theorem official_at_most_rank_values : atMostRankValues = {5, 28} := by
  ext s
  constructor
  · rintro ⟨p, b, hp, hb, hcard, hs, ht⟩
    rcases primeTerms_rank p hp with ⟨i, hi, hci, hsum⟩
    have hspos : 0 < s := by
      rw [hs, hsum]
      exact prime_sum_pos i hi
    have hpos : 0 < b := by
      by_contra! hb0
      have hempty : nonprimeTerms b = ∅ := by
        exact Finset.eq_empty_iff_forall_notMem.mpr fun z hz => by
          have hzb := Finset.mem_Icc.mp (Finset.mem_filter.mp hz).1
          omega
      rw [hempty, Finset.sum_empty] at ht
      omega
    rcases nonprimeTerms_rank b hb hpos with ⟨j, hj, hcj, hsum'⟩
    rw [hci, hcj] at hcard
    have he : primeRankSum i = nonprimeRankSum j := by rw [← hsum, ← hsum', ← hs, ← ht]
    rcases ((nonprime_rank_le_iff hi hj hcard).mp he).2 with rfl | rfl
    · have result : s = 5 := hs.trans (hsum.trans small_rank_values.2.1.1)
      simp [result]
    · have result : s = 28 := hs.trans (hsum.trans small_rank_values.2.2.2.2.1)
      simp [result]
  · intro h
    rw [← official_equal_rank_values] at h
    rcases h with ⟨p, b, hp, hb, hcard, hs, ht⟩
    exact ⟨p, b, hp, hb, hcard.symm.le, hs, ht⟩

private theorem five_not_integerSum : (5 : ℤ) ∉ integerSums := by
  rintro ⟨z, hz⟩
  change Progress.total z = 5 at hz
  have hpos : 0 ≤ z := by
    by_contra! hn
    simp [Progress.total, Finset.Icc_eq_empty_of_lt (show z < 1 by omega)] at hz
  have h := Progress.twice_total z.toNat
  rw [Int.toNat_of_nonneg hpos, hz] at h
  by_cases ht : z ≤ 2
  · nlinarith only [h, mul_nonneg (show 0 ≤ 2 - z by omega) (show 0 ≤ z + 3 by omega)]
  · nlinarith only [h, mul_nonneg (show 0 ≤ z - 3 by omega) (show 0 ≤ z + 4 by omega)]

/-- The original three sums have a unique common value when the two filtered prefixes have equal rank. -/
theorem official_equal_rank_triple :
    integerSums ∩ equalRankValues = {28} := by
  rw [official_equal_rank_values]
  ext s
  constructor
  · rintro ⟨hle, hr⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl
    · exact (five_not_integerSum hle).elim
    · rfl
  · intro h
    have he : s = 28 := h
    subst s
    exact ⟨Progress.witness.1.1, by simp⟩

/-- The only triple with at most as many nonprime terms as prime terms is 28. -/
theorem official_at_most_rank_triple : integerSums ∩ atMostRankValues = {28} := by
  rw [official_at_most_rank_values, ← official_equal_rank_values]
  exact official_equal_rank_triple

#print axioms equal_rank_iff
#print axioms nonprime_rank_le_iff
#print axioms official_equal_rank_values
#print axioms official_equal_rank_triple
#print axioms official_at_most_rank_values
#print axioms official_at_most_rank_triple

end OMA.S_mo_212985.EqualRanks
