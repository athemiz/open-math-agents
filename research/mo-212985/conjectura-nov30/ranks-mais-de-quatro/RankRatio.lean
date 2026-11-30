import FourRanksCount
import ThreeToOne

namespace OMA.S_mo_212985.FourRanks

open EqualRanks ChebyshevRanks

local instance : DecidablePred positiveNonprime :=
  fun n => inferInstanceAs (Decidable (0 < n ∧ ¬ n.Prime))

private theorem countPartition (x : ℕ) :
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

/-- A linear prime-count bound, with intercept `c` in units of rank. -/
def CountEnvelope (a c : ℤ) : Prop :=
  ∀ n : ℕ, a * (Nat.count Nat.Prime n : ℤ) ≤ n + a * c

private theorem primeTermLower {a c : ℤ} (h : CountEnvelope a c) (n : ℕ) :
    a * (n : ℤ) ≤ (Nat.nth Nat.Prime n : ℤ) + a * c := by
  have hn := h (Nat.nth Nat.Prime n)
  rwa [Nat.count_nth_of_infinite primes_infinite] at hn

private theorem nonprimeTermUpper {a c : ℤ} (h : CountEnvelope a c) (n : ℕ) :
    (a - 1) * (Nat.nth positiveNonprime n : ℤ) ≤ a * (n : ℤ) + a * c + a := by
  let b := Nat.nth positiveNonprime n
  have hb : 0 < b := (Nat.nth_mem_of_infinite nonprimes_infinite n).1
  have ht := countPartition b
  rw [if_neg (by omega : b ≠ 0), Nat.count_nth_of_infinite nonprimes_infinite] at ht
  have hc := h b
  zify at ht
  have hm := congrArg (fun z : ℤ => a * z) ht
  change (a - 1) * (b : ℤ) ≤ _
  nlinarith only [hc, hm]

private theorem primeSumLower {a c : ℤ} (h : CountEnvelope a c) (i : ℕ) :
    a * (i : ℤ) * (i - 1) ≤ 2 * primeRankSum i + 2 * a * c * i := by
  induction i with
  | zero => simp [primeRankSum]
  | succ i ih =>
    rw [show primeRankSum (i + 1) = primeRankSum i + (Nat.nth Nat.Prime i : ℤ) from
      Finset.sum_range_succ _ _, Nat.cast_succ]
    nlinarith only [ih, primeTermLower h i]

theorem nonprimeSumUpper {a c : ℤ} (h : CountEnvelope a c) (j : ℕ) :
    2 * (a - 1) * nonprimeRankSum j ≤ a * (j : ℤ) * (j + 2 * c + 1) := by
  induction j with
  | zero => simp [nonprimeRankSum]
  | succ j ih =>
    rw [show nonprimeRankSum (j + 1) = nonprimeRankSum j + (Nat.nth positiveNonprime j : ℤ) from
      Finset.sum_range_succ _ _, Nat.cast_succ]
    nlinarith only [ih, nonprimeTermUpper h j]

theorem compareRanks {a c : ℤ} (ha : 1 < a) (h : CountEnvelope a c) {i j : ℕ}
    (he : primeRankSum i = nonprimeRankSum j) :
    (a - 1) * (i : ℤ)^2 - (j : ℤ)^2 ≤ (2 * c + 1) * ((a - 1) * (i : ℤ) + j) := by
  have hp := primeSumLower h i
  rw [he] at hp
  have hp' := mul_le_mul_of_nonneg_left hp (show 0 ≤ a - 1 by omega)
  apply (mul_le_mul_iff_right₀ (show 0 < a by omega)).mp
  nlinarith only [hp', nonprimeSumUpper h j]

/-- `rationalRankValues m n` is the two-prefix intersection subject to `n j ≤ m i`. -/
def rationalRankValues (m n : ℕ) : Set ℤ :=
  { y | ∃ p b : ℤ, p.toNat.Prime ∧ ¬ b.toNat.Prime ∧
      n * (nonprimeTerms b).card ≤ m * (primeTerms p).card ∧
      y = (∑ z ∈ primeTerms p, z) ∧ y = (∑ z ∈ nonprimeTerms b, z) }

theorem officialOfRankCap {m n : ℕ} (hnm : n ≤ m)
    (hcap : ∀ {i j : ℕ}, 0 < i → n * j ≤ m * i → primeRankSum i = nonprimeRankSum j →
      nonprimeRankSum j ≤ 210306232365867099) :
    integerSums ∩ rationalRankValues m n = {28} := by
  ext y
  constructor
  · rintro ⟨ht, p, b, hp, hb, hji, hP, hC⟩
    obtain ⟨i, hi, hci, hs⟩ := primeTerms_rank p hp
    have limit : y ≤ 210306232365867099 := by
      by_cases hbpos : 0 < b
      · obtain ⟨j, _, hcj, hs'⟩ := nonprimeTerms_rank b hb hbpos
        rw [hci, hcj] at hji
        have he : primeRankSum i = nonprimeRankSum j := by
          rw [← hs, ← hs', ← hP, ← hC]
        rw [hC, hs']
        exact hcap hi hji he
      · have empty : nonprimeTerms b = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro z hz
          have hz' := Finset.mem_Icc.mp (Finset.mem_filter.mp hz).1
          omega
        rw [empty, Finset.sum_empty] at hC
        omega
    have mem : y ∈ (integerSums ∩ nonprimeSums ∩ primeSums) ∩
        Set.Iic (210306232365867099 : ℤ) :=
      ⟨⟨⟨ht, ⟨b, hb, hC⟩⟩, ⟨p, hp, hP⟩⟩, limit⟩
    rwa [LowerFactors.Range.AfterSixthExtension.certified_rounded_bound] at mem
  · rintro (rfl : y = 28)
    refine ⟨Progress.witness.1.1, 11, 9, by decide, by decide, ?_, by decide, by decide⟩
    have hp : (primeTerms 11).card = 5 := by decide
    have hb : (nonprimeTerms 9).card = 5 := by decide
    rw [hp, hb]
    exact Nat.mul_le_mul_right _ hnm

theorem countEnvelopeEighteen : CountEnvelope 18 2690000 := by
  intro n
  exact_mod_cast prime_count_eighteen n

/-- The existing count envelope suffices for `j/i ≤ 403/100`. -/
theorem official_four_point_zero_three : integerSums ∩ rationalRankValues 403 100 = {28} := by
  apply officialOfRankCap (by decide)
  intro i j hi hji he
  have rate : (100 : ℤ) * j ≤ 403 * (i : ℤ) := by exact_mod_cast hji
  have rsq := mul_self_le_mul_self (show (0 : ℤ) ≤ 100 * j by positivity) rate
  have bounds := compareRanks (by decide : (1 : ℤ) < 18) countEnvelopeEighteen he
  have hmul : (i : ℤ) * (7591 * (i : ℤ)) ≤ (i : ℤ) * (5380001 * 210300) := by
    nlinarith only [bounds, rsq, rate]
  have hcore := (mul_le_mul_iff_right₀ (show (0 : ℤ) < i by exact_mod_cast hi)).mp hmul
  have hi' : (i : ℤ) ≤ 149046793 := by omega
  have hj : (j : ℤ) ≤ 600658575 := by omega
  have hprod : (j : ℤ) * (j + 5380001) ≤ 600658575 * 606038576 :=
    mul_le_mul hj (by omega) (by positivity) (by norm_num)
  nlinarith only [nonprimeSumUpper countEnvelopeEighteen j, hprod]

#print axioms official_four_point_zero_three

end OMA.S_mo_212985.FourRanks
