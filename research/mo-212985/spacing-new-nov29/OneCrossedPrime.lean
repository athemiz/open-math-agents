import BaseDaProva
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Linarith

namespace OMA.S_mo_212985.OneCrossedPrime

open Progress

private theorem prime_prefix_mono : Monotone primes := by
  intro a b order
  unfold primes
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro z member
    obtain ⟨window, prime⟩ := Finset.mem_filter.mp member
    obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp window
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨lo, hi.trans order⟩, prime⟩
  · intro z member _
    have lo := (Finset.mem_Icc.mp (Finset.mem_filter.mp member).1).1
    omega

private theorem prime_prefix_difference {B B' q : ℕ} (lo : B < q) (hi : q ≤ B')
    (prime : q.Prime) (unique : ∀ r : ℕ, B < r → r ≤ B' → r.Prime → r = q) :
    primes (B' : ℤ) = primes (B : ℤ) + q := by
  have window :
      (Finset.Icc (2 : ℤ) (B' : ℤ)).filter (fun z => z.toNat.Prime) =
      insert (q : ℤ) ((Finset.Icc 2 (B : ℤ)).filter (fun z => z.toNat.Prime)) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
    constructor
    · rintro ⟨⟨lower, upper⟩, isPrime⟩
      by_cases old : z ≤ (B : ℤ)
      · exact Or.inr ⟨⟨lower, old⟩, isPrime⟩
      · have value := unique z.toNat (by omega) (by omega) isPrime
        exact Or.inl (by omega)
    · rintro (rfl | ⟨⟨lower, upper⟩, isPrime⟩)
      · have lower := prime.two_le
        exact ⟨⟨by omega, by omega⟩, by simpa using prime⟩
      · exact ⟨⟨lower, by omega⟩, isPrime⟩
  unfold primes
  rw [window, Finset.sum_insert]
  · exact add_comm _ _
  · simp only [Finset.mem_filter, Finset.mem_Icc]
    omega

private theorem cutoff_lt_prime_prefix {B : ℕ} (large : 4 ≤ B) :
    (B : ℤ) < primes (B : ℤ) := by
  induction B using Nat.strong_induction_on with
  | h B ih =>
    by_cases sm : B < 8
    · interval_cases B <;> decide
    · obtain ⟨q, qp, first, last⟩ := Nat.bertrand (B / 2) (by omega)
      have prev := ih (q - 1) (by omega) (by omega)
      have step := prime_prefix_difference (B := q - 1) (B' := q) (q := q)
        (by omega) (by omega) qp (by omega)
      have largeEnough := prime_prefix_mono (show (q : ℤ) ≤ B by omega)
      omega

private theorem one_prime_algebra {H h t a q : ℕ} (Htwo : 2 ≤ H) (htwo : 2 ≤ h)
    (prime : q.Prime) (qupper : q < t + h + H)
    (delta : 2 * (q : ℤ) = (H : ℤ) * (2 * t + 2 * h + H + 1) - (a : ℤ) * (2 * t + a + 1)) :
    H < a ∧ (q : ℤ) + t + 1 ≤ (H : ℤ) * ((h : ℤ) - 1) := by
  have aBig : H < a := by
    by_contra! small
    rcases small.lt_or_eq with strict | equal
    · have remaining := mul_nonneg (show 0 ≤ (H : ℤ) - 1 - a by omega)
        (show 0 ≤ 2 * (t : ℤ) + H + a by omega)
      have hTerm := mul_nonneg (show 0 ≤ (H : ℤ) - 1 by omega) (show 0 ≤ (h : ℤ) by omega)
      have upper : (q : ℤ) < (t : ℤ) + h + H := by omega
      nlinarith only [delta, remaining, hTerm, upper]
    · subst a
      have prodEq : (q : ℤ) = (H : ℤ) * h := by nlinarith only [delta]
      have natEq : q = H * h := by exact_mod_cast prodEq
      have forced := (prime.eq_one_or_self_of_dvd H ⟨h, natEq⟩).resolve_left (by omega)
      subst q
      have prodLower := Nat.mul_le_mul_left H htwo
      omega
  refine ⟨aBig, ?_⟩
  have remaining := mul_nonneg (show 0 ≤ (a : ℤ) - H - 1 by omega)
    (show 0 ≤ 2 * (t : ℤ) + a + H + 2 by omega)
  nlinarith only [delta, remaining]

/-- Two genuine triangular nonprime prefixes with just one prime between their
cutoffs require at least one more triangular summand than integer positions. -/
theorem genuine_one_prime_spacing {B B' t t' q : ℕ} (large : 4 ≤ B)
    (first : total (t : ℤ) = others (B : ℤ))
    (second : total (t' : ℤ) = others (B' : ℤ))
    (lo : B < q) (hi : q < B') (prime : q.Prime)
    (unique : ∀ r : ℕ, B < r → r ≤ B' → r.Prime → r = q) :
    B' - B < t' - t ∧ (q : ℤ) + t + 1 ≤ ((B' : ℤ) - B) * ((B : ℤ) - t - 1) := by
  have firstEq := partition (B : ℤ)
  have secondEq := partition (B' : ℤ)
  rw [← first] at firstEq
  rw [← second] at secondEq
  have diff := prime_prefix_difference lo hi.le prime unique
  have mass := cutoff_lt_prime_prefix large
  have htwo : t + 2 ≤ B := by
    by_contra! big
    have either : B ≤ t ∨ t + 1 = B := by omega
    rcases either with largeT | eq
    · have squareOrder := mul_nonneg (show 0 ≤ (t : ℤ) - B by omega)
        (show 0 ≤ (t : ℤ) + B + 1 by omega)
      nlinarith only [squareOrder, firstEq, twice_total B, twice_total t, mass]
    · have tReal : (t : ℤ) + 1 = B := by omega
      have twiceB := twice_total B
      rw [← tReal] at mass firstEq twiceB
      nlinarith only [firstEq, twiceB, twice_total t, mass]
  have tlarge : t < t' := by
    by_contra! rev
    have sumOrder := mul_nonneg (show 0 ≤ (t : ℤ) - t' by omega)
        (show 0 ≤ (t : ℤ) + t' + 1 by omega)
    have more := mul_nonneg (show 0 ≤ (B' : ℤ) - q by omega)
        (show 0 ≤ (B' : ℤ) + B + 1 by omega)
    have gap := mul_nonneg (show 0 ≤ (q : ℤ) - B - 1 by omega)
        (show 0 ≤ (B' : ℤ) + B + 1 by omega)
    have space : (q : ℤ) < B' := by omega
    nlinarith only [sumOrder, more, gap, space, firstEq, secondEq, diff,
      twice_total B, twice_total B', twice_total t, twice_total t']
  have hCast : ((B - t : ℕ) : ℤ) = (B : ℤ) - t := by omega
  have HCast : ((B' - B : ℕ) : ℤ) = (B' : ℤ) - B := by omega
  have aCast : ((t' - t : ℕ) : ℤ) = (t' : ℤ) - t := by omega
  have delta : 2 * (q : ℤ) = ((B' - B : ℕ) : ℤ) * (2 * t + 2 * ((B - t : ℕ) : ℤ) +
      ((B' - B : ℕ) : ℤ) + 1) - ((t' - t : ℕ) : ℤ) * (2 * t + ((t' - t : ℕ) : ℤ) + 1) := by
    rw [hCast, HCast, aCast]
    nlinarith only [firstEq, secondEq, diff, twice_total B, twice_total B', twice_total t, twice_total t']
  have result := one_prime_algebra (H := B' - B) (h := B - t) (t := t) (a := t' - t)
    (by omega) (by omega) prime (by omega) delta
  exact ⟨result.1, by simpa only [hCast, HCast] using result.2⟩

#print axioms genuine_one_prime_spacing

end OMA.S_mo_212985.OneCrossedPrime
