import ParidadeDosParesCoprimos
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.PrimeCounting

namespace OMA.S_mo_212985.TerminalParity

open scoped BigOperators

/-- The parity of the number of squarefree divisors is the indicator of `g = 1`. -/
theorem sum_squarefree_divisors_zmod_two (g : ℕ) :
    (∑ d ∈ g.divisors, if Squarefree d then (1 : ZMod 2) else 0) =
      if g = 1 then 1 else 0 := by
  by_cases hg : g = 0
  · simp [hg]
  rw [← Finset.sum_filter, Nat.sum_divisors_filter_squarefree hg, Finset.sum_const,
    nsmul_one, Finset.card_powerset, Nat.factors_eq]
  change ((2 ^ g.primeFactors.card : ℕ) : ZMod 2) = if g = 1 then 1 else 0
  by_cases h₁ : g = 1
  · simp [h₁]
  · rw [if_neg h₁, ZMod.natCast_eq_zero_iff_even]
    have hcard := (Nat.nonempty_primeFactors.mpr (by omega : 1 < g)).card_pos
    exact Nat.even_pow.mpr ⟨by decide, ne_of_gt hcard⟩

/-- Divisor sum for the coprimality indicator in characteristic two. -/
theorem sum_squarefree_gcd_zmod_two (a b : ℕ) :
    (∑ d ∈ (a.gcd b).divisors, if Squarefree d then (1 : ZMod 2) else 0) =
      if a.Coprime b then 1 else 0 := by
  simp only [sum_squarefree_divisors_zmod_two, Nat.coprime_iff_gcd_eq_one]

/-- The count in one product fiber modulo two is the prime-power indicator. -/
theorem card_increasingCoprimeFactorPairs_zmod_two {m : ℕ} (hm : 1 < m) :
    ((increasingCoprimeFactorPairs m).card : ZMod 2) =
      if IsPrimePow m then 1 else 0 := by
  by_cases hp : IsPrimePow m
  · rw [if_pos hp, ZMod.natCast_eq_one_iff_odd]
    exact (odd_card_increasingCoprimeFactorPairs_iff hm).mpr hp
  · rw [if_neg hp, ZMod.natCast_eq_zero_iff_even, ← Nat.not_odd_iff_even]
    exact fun h => hp ((odd_card_increasingCoprimeFactorPairs_iff hm).mp h)

/-- The nonprime prime powers up to `n`. -/
def higherPrimePowers (n : ℕ) : Finset ℕ :=
  (Finset.Icc 2 n).filter (fun m => IsPrimePow m ∧ ¬m.Prime)

/-- Count prime powers by their exponent, starting at exponent two. -/
def higherPrimePowerCount (n : ℕ) : ℕ :=
  ∑ e ∈ Finset.Icc 2 n.log2, (Nat.primesLE (Nat.nthRoot e n)).card

/-- Prime powers with exponent at least two are counted once each. -/
theorem card_higherPrimePowers (n : ℕ) :
    (higherPrimePowers n).card = higherPrimePowerCount n := by
  let reps := (Finset.Icc 2 n.log2).sigma (fun e => Nat.primesLE (Nat.nthRoot e n))
  have hcard : reps.card = (higherPrimePowers n).card := by
    refine Finset.card_bij (fun ep _ => ep.2 ^ ep.1) ?_ ?_ ?_
    · intro ep hep
      simp only [reps, Finset.mem_sigma, Finset.mem_Icc, Nat.mem_primesLE] at hep
      obtain ⟨⟨he, _⟩, hpRoot, hp⟩ := hep
      have he₀ : ep.1 ≠ 0 := by omega
      have hpow : IsPrimePow (ep.2 ^ ep.1) :=
        (isPrimePow_nat_iff _).mpr ⟨ep.2, ep.1, hp, by omega, rfl⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hpow.two_le, (Nat.le_nthRoot_iff he₀).mp hpRoot⟩,
          hpow, Nat.Prime.not_prime_pow he⟩
    · rintro ⟨e, p⟩ hep ⟨f, q⟩ hfq heq
      simp only [reps, Finset.mem_sigma, Finset.mem_Icc, Nat.mem_primesLE] at hep hfq
      obtain ⟨⟨he, _⟩, _, hp⟩ := hep
      obtain ⟨⟨hf, _⟩, _, hq⟩ := hfq
      change p ^ e = q ^ f at heq
      have he₀ : e ≠ 0 := by omega
      have hf₀ : f ≠ 0 := by omega
      obtain ⟨rfl, rfl⟩ := hp.pow_inj' hq he₀ hf₀ heq
      rfl
    · intro m hm
      obtain ⟨hrange, hpPow, hnp⟩ := Finset.mem_filter.mp hm
      obtain ⟨hm₂, hmn⟩ := Finset.mem_Icc.mp hrange
      obtain ⟨p, e, hp, he, heq⟩ := (isPrimePow_nat_iff m).mp hpPow
      have he₂ : 2 ≤ e := by
        by_contra! h
        have he₁ : e = 1 := by omega
        rw [he₁, pow_one] at heq
        exact hnp (heq ▸ hp)
      have hle : p ^ e ≤ n := heq ▸ hmn
      have helog : e ≤ n.log2 := (Nat.le_log2 (by omega)).mpr
        ((Nat.pow_le_pow_left hp.two_le e).trans hle)
      refine ⟨⟨e, p⟩, ?_, heq⟩
      exact Finset.mem_sigma.mpr
        ⟨Finset.mem_Icc.mpr ⟨he₂, helog⟩,
          Nat.mem_primesLE.mpr ⟨(Nat.le_nthRoot_iff (by omega : e ≠ 0)).mpr hle, hp⟩⟩
  rw [← hcard, higherPrimePowerCount]
  exact Finset.card_sigma _ _

private theorem card_filter_cast (s : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((s.filter P).card : ZMod 2) = ∑ m ∈ s, if P m then 1 else 0 := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_one]

/-- Prime-counting parity expressed by the counts of coprime factor pairs on each product fiber. -/
theorem prime_counting_by_products_zmod_two (n : ℕ) :
    (n.primeCounting : ZMod 2) =
      (∑ m ∈ Finset.Icc 2 n, ((increasingCoprimeFactorPairs m).card : ZMod 2)) -
        (higherPrimePowerCount n : ZMod 2) := by
  have hpr : n.primesLE = (Finset.Icc 2 n).filter Nat.Prime := by
    ext p
    simp only [Nat.mem_primesLE, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun h => ⟨⟨h.2.two_le, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
  rw [eq_sub_iff_add_eq, ← Nat.primesLE_card_eq_primeCounting, hpr, ← card_higherPrimePowers]
  rw [higherPrimePowers, card_filter_cast, card_filter_cast, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  have hm₂ : 1 < m := (Finset.mem_Icc.mp hm).1
  rw [card_increasingCoprimeFactorPairs_zmod_two hm₂]
  by_cases hp : m.Prime
  · simp [hp, hp.isPrimePow]
  · simp [hp]

/-- Reindex the coprime factor pairs from product fibers to their two factors. -/
theorem sum_pairs_by_products_zmod_two (n : ℕ) :
    (∑ m ∈ Finset.Icc 2 n, ((increasingCoprimeFactorPairs m).card : ZMod 2)) =
      ∑ a ∈ Finset.Icc 1 n.sqrt, ∑ b ∈ Finset.Ioc a (n / a),
        if a.Coprime b then (1 : ZMod 2) else 0 := by
  let products := (Finset.Icc 2 n).sigma increasingCoprimeFactorPairs
  let factors := (Finset.Icc 1 n.sqrt).sigma
    (fun a => (Finset.Ioc a (n / a)).filter (fun b => a.Coprime b))
  have hcard : products.card = factors.card := by
    refine Finset.card_nbij' (fun x => ⟨x.2.1, x.2.2⟩) (fun x => ⟨x.1 * x.2, (x.1, x.2)⟩)
      ?_ ?_ ?_ ?_
    · rintro ⟨m, a, b⟩ hm
      obtain ⟨hmRange, hp⟩ := Finset.mem_sigma.mp hm
      change m ∈ Finset.Icc 2 n at hmRange
      obtain ⟨hm₂, hmn⟩ := Finset.mem_Icc.mp hmRange
      have hm₀ : m ≠ 0 := by omega
      obtain ⟨heq, hc, hab⟩ := (mem_increasingCoprimeFactorPairs hm₀).mp hp
      have ha : 0 < a := by
        apply Nat.pos_of_ne_zero
        intro h
        simp only [h, zero_mul] at heq
        exact hm₀ heq.symm
      have hmSquare : a * a ≤ n := by
        calc
          a * a ≤ a * b := Nat.mul_le_mul_left a hab.le
          _ = m := heq
          _ ≤ n := hmn
      have hdiv : b ≤ n / a := (Nat.le_div_iff_mul_le ha).mpr (by simpa [mul_comm b a, heq] using hmn)
      exact Finset.mem_sigma.mpr
        ⟨Finset.mem_Icc.mpr ⟨ha, Nat.le_sqrt.mpr hmSquare⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hab, hdiv⟩, hc⟩⟩
    · rintro ⟨a, b⟩ hab
      obtain ⟨haRange, hbFilter⟩ := Finset.mem_sigma.mp hab
      change a ∈ Finset.Icc 1 n.sqrt at haRange
      change b ∈ (Finset.Ioc a (n / a)).filter (fun b => a.Coprime b) at hbFilter
      obtain ⟨ha, _⟩ := Finset.mem_Icc.mp haRange
      obtain ⟨hbRange, hc⟩ := Finset.mem_filter.mp hbFilter
      obtain ⟨hlt, hdiv⟩ := Finset.mem_Ioc.mp hbRange
      have hab₂ : 2 ≤ a * b := calc
        2 ≤ b := by omega
        _ = 1 * b := (one_mul b).symm
        _ ≤ a * b := Nat.mul_le_mul_right b ha
      have hprod : a * b ≤ n := by
        simpa [mul_comm b a] using (Nat.le_div_iff_mul_le ha).mp hdiv
      have hab₀ : a * b ≠ 0 := by omega
      exact Finset.mem_sigma.mpr
        ⟨Finset.mem_Icc.mpr ⟨hab₂, hprod⟩,
          (mem_increasingCoprimeFactorPairs hab₀).mpr ⟨rfl, hc, hlt⟩⟩
    · rintro ⟨m, a, b⟩ hm
      obtain ⟨hmRange, hp⟩ := Finset.mem_sigma.mp hm
      change m ∈ Finset.Icc 2 n at hmRange
      have hm₀ : m ≠ 0 := by have := (Finset.mem_Icc.mp hmRange).1; omega
      have heq := ((mem_increasingCoprimeFactorPairs hm₀).mp hp).1
      change (⟨a * b, (a, b)⟩ : Σ _ : ℕ, ℕ × ℕ) = ⟨m, (a, b)⟩
      rw [heq]
    · rintro ⟨a, b⟩ _
      rfl
  have hcast := congrArg (fun k : ℕ => (k : ZMod 2)) hcard
  simp only [products, factors, Finset.card_sigma, Nat.cast_sum] at hcast
  rw [hcast]
  apply Finset.sum_congr rfl
  intro a _
  exact card_filter_cast (Finset.Ioc a (n / a)) (fun b => a.Coprime b)

/-- The complete prime-counting parity identity in the variables used by the divisor reindexing. -/
theorem prime_counting_zmod_two (n : ℕ) :
    (n.primeCounting : ZMod 2) =
      (∑ a ∈ Finset.Icc 1 n.sqrt, ∑ b ∈ Finset.Ioc a (n / a),
        if a.Coprime b then (1 : ZMod 2) else 0) - (higherPrimePowerCount n : ZMod 2) := by
  rw [prime_counting_by_products_zmod_two, sum_pairs_by_products_zmod_two]

end OMA.S_mo_212985.TerminalParity

#print axioms OMA.S_mo_212985.TerminalParity.prime_counting_zmod_two
#print axioms OMA.S_mo_212985.TerminalParity.sum_squarefree_gcd_zmod_two
