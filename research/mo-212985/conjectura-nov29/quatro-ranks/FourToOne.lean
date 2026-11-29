import FourRanksCount
import ThreeToOne

namespace OMA.S_mo_212985.FourRanks

open EqualRanks ChebyshevRanks

local instance : DecidablePred positiveNonprime :=
  fun n => inferInstanceAs (Decidable (0 < n ∧ ¬ n.Prime))

private theorem count_partition (x : ℕ) :
    Nat.count Nat.Prime x + Nat.count positiveNonprime x + (if x = 0 then 0 else 1) = x := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [Nat.count_succ, Nat.count_succ]
    by_cases hx : x = 0
    · subst x
      decide
    · by_cases hp : x.Prime
      · have hnp : ¬ positiveNonprime x := fun h => h.2 hp
        simp [hp, hnp, hx] at ih ⊢
        omega
      · have hnp : positiveNonprime x := ⟨by omega, hp⟩
        simp [hp, hnp, hx] at ih ⊢
        omega

private theorem prime_term_lower (n : ℕ) :
    18 * (n : ℤ) ≤ (Nat.nth Nat.Prime n : ℤ) + 48420000 := by
  have hc := prime_count_eighteen (Nat.nth Nat.Prime n)
  rw [Nat.count_nth_of_infinite primes_infinite] at hc
  exact_mod_cast hc

private theorem nonprime_term_upper (n : ℕ) :
    17 * (Nat.nth positiveNonprime n : ℤ) ≤ 18 * (n : ℤ) + 48420018 := by
  let b := Nat.nth positiveNonprime n
  have hpos : 0 < b := (Nat.nth_mem_of_infinite nonprimes_infinite n).1
  have ht := count_partition b
  rw [if_neg (by omega : b ≠ 0), Nat.count_nth_of_infinite nonprimes_infinite] at ht
  have hc := prime_count_eighteen b
  zify at hc ht
  change 17 * (b : ℤ) ≤ _
  omega

private theorem prime_sum_lower (i : ℕ) :
    18 * (i : ℤ) * (i - 1) ≤ 2 * primeRankSum i + 96840000 * i := by
  induction i with
  | zero => simp [primeRankSum]
  | succ i ih =>
    rw [show primeRankSum (i + 1) = primeRankSum i + (Nat.nth Nat.Prime i : ℤ) from
      Finset.sum_range_succ _ _, Nat.cast_succ]
    nlinarith only [ih, prime_term_lower i]

private theorem nonprime_sum_upper (j : ℕ) :
    34 * nonprimeRankSum j ≤ 18 * (j : ℤ) * (j - 1) + 96840036 * j := by
  induction j with
  | zero => simp [nonprimeRankSum]
  | succ j ih =>
    rw [show nonprimeRankSum (j + 1) =
      nonprimeRankSum j + (Nat.nth positiveNonprime j : ℤ) from
      Finset.sum_range_succ _ _, Nat.cast_succ]
    nlinarith only [ih, nonprime_term_upper j]

/-- The count envelope excludes prime ranks above 112,980,021 when `j ≤ 4i`. -/
theorem rank_bound_four {i j : ℕ} (hi : 0 < i) (hji : j ≤ 4 * i)
    (he : primeRankSum i = nonprimeRankSum j) : i ≤ 112980021 := by
  have a := prime_sum_lower i
  rw [he] at a
  have e : 17 * (i : ℤ)^2 - (j : ℤ)^2 ≤ 5380001 * (17 * (i : ℤ) + j) := by
    nlinarith only [a, nonprime_sum_upper j]
  have ji : (j : ℤ) ≤ 4 * (i : ℤ) := by exact_mod_cast hji
  have js := mul_self_le_mul_self (show (0 : ℤ) ≤ j by positivity) ji
  have hi' : (0 : ℤ) < i := by exact_mod_cast hi
  have claim : (i : ℤ) ≤ 112980021 := by
    apply (mul_le_mul_iff_left₀ hi').mp
    nlinarith only [e, ji, js]
  exact_mod_cast claim

theorem bounded_rank_mass_four {y : ℤ} (h : y ∈ boundedRankValues 4) :
    y ≤ 204231762774487140 := by
  obtain ⟨p, b, hp, hb, hji, hpSum, hbSum⟩ := h
  obtain ⟨i, hi, hci, hs⟩ := primeTerms_rank p hp
  by_cases hbpos : 0 < b
  · obtain ⟨j, _, hcj, hs'⟩ := nonprimeTerms_rank b hb hbpos
    rw [hci, hcj] at hji
    have he : primeRankSum i = nonprimeRankSum j := by
      rw [← hs, ← hs', ← hpSum, ← hbSum]
    have hJ : (j : ℤ) ≤ 451920084 := by
      have := rank_bound_four hi hji he
      omega
    rw [hbSum, hs']
    refine (nonprime_sum_simple j).trans ?_
    calc
      (j : ℤ) * (j + 1) ≤ 451920084 * 451920085 :=
        mul_le_mul hJ (by omega) (by positivity) (by positivity)
      _ = 204231762774487140 := by norm_num
  · have empty : nonprimeTerms b = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro z hz
      have hz' := Finset.mem_Icc.mp (Finset.mem_filter.mp hz).1
      omega
    rw [empty, Finset.sum_empty] at hbSum
    omega

/-- Among the three official sums with at most four nonprimes per prime,
the only common value is 28, at all heights. -/
theorem official_four_to_one : integerSums ∩ boundedRankValues 4 = {28} := by
  ext y
  constructor
  · rintro ⟨ht, hb⟩
    have limit := bounded_rank_mass_four hb
    obtain ⟨p, b, hp, hnb, _, hs, hs'⟩ := hb
    have mem : y ∈ (integerSums ∩ nonprimeSums ∩ primeSums) ∩
        Set.Iic (210306232365867099 : ℤ) :=
      ⟨⟨⟨ht, ⟨b, hnb, hs'⟩⟩, ⟨p, hp, hs⟩⟩, by change y ≤ _; omega⟩
    rwa [LowerFactors.Range.AfterSixthExtension.certified_rounded_bound] at mem
  · rintro (rfl : y = 28)
    exact ⟨Progress.witness.1.1, 11, 9, by decide, by decide, by decide, by decide, by decide⟩

#print axioms rank_bound_four
#print axioms bounded_rank_mass_four
#print axioms official_four_to_one

end OMA.S_mo_212985.FourRanks
