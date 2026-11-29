import IntegralQuarticModel
import RationalModelDenominator
import BaseDaProva

namespace OMA.S_mo_212985.DiscriminantSupport

open OMA.S_mo_212985.Progress

/-- The j-invariant as a reduced rational number, evaluated on the integral model. -/
def cutJ (p t b : ℕ) : ℚ :=
  jFraction (cutModel p t b).c₄ (cutModel p t b).Δ

def denominatorPrimes (x : ℚ) : Set ℕ := {r | r.Prime ∧ r ∣ x.den}

theorem cutJ_eq_mathlib_j (p t b : ℕ)
    [((cutModel p t b).map (Int.castRingHom ℚ)).IsElliptic] :
    cutJ p t b = ((cutModel p t b).map (Int.castRingHom ℚ)).j := by
  simp [cutJ, jFraction, Rat.divInt_eq_div, WeierstrassCurve.j,
    Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ', div_eq_mul_inv, mul_comm]

theorem terminal_in_j_den {p t b : ℕ} (hp : p.Prime)
    (ht : 0 < t) (htb : t < b) (scale : 4 * b < p) :
    p ∈ denominatorPrimes (cutJ p t b) := by
  have hbp : b < p := by omega
  have hn : (cutModel p t b).Δ ≠ 0 := by
    rw [cut_discriminant _ _ _ htb.le hbp.le]
    have h : (0 : ℤ) < supportProduct p t b := by exact_mod_cast support_pos ht htb hbp
    positivity
  exact ⟨hp, terminal_dvd_j_den hp hn (terminal_dvd_discriminant htb.le hbp.le)
    (terminal_not_dvd_c4 hp ht htb scale)⟩

theorem dvd_support_of_j_den {r p t b : ℕ} (large : 2 < r)
    (htb : t ≤ b) (hbp : b ≤ p) (mem : r ∈ denominatorPrimes (cutJ p t b)) :
    r ∣ supportProduct p t b := by
  obtain ⟨prime, divides⟩ := mem
  have h := divides.trans (j_den_divides (cutModel p t b).c₄ (cutModel p t b).Δ)
  rw [cut_discriminant _ _ _ htb hbp] at h
  have absEq : (2 ^ 26 * (supportProduct p t b : ℤ) ^ 2).natAbs =
      2 ^ 26 * (supportProduct p t b) ^ 2 := by
    simp [Int.natAbs_mul]
  rw [absEq] at h
  rcases prime.dvd_mul.mp h with two | product
  · have small := Nat.le_of_dvd (by decide : 0 < 2) (prime.dvd_of_dvd_pow two)
    omega
  · exact prime.dvd_of_dvd_pow product

theorem primes_mono : Monotone primes := by
  intro x y hxy
  unfold primes
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n hn
    obtain ⟨interval, prime⟩ := Finset.mem_filter.mp hn
    obtain ⟨lower, upper⟩ := Finset.mem_Icc.mp interval
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨lower, upper.trans hxy⟩, prime⟩
  · intro n hn _
    have lower := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    omega

theorem total_mono : Monotone total := by
  intro x y hxy
  unfold total
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hxy)
  intro n hn _
  have lower := (Finset.mem_Icc.mp hn).1
  omega

/-- At least one of the two terminal primes distinguishes the reduced denominators. -/
theorem terminal_primes_distinguish {p q t b s c : ℕ}
    (hp : p.Prime) (hq : q.Prime) (order : p < q)
    (ht : 0 < t) (htb : t < b) (hs : 0 < s) (hsc : s < c)
    (oldScale : 4 * b < p) (newScale : 4 * c < q)
    (laterHit : primes q = total s)
    (growth : total ((b : ℤ) + 1) < primes ((p + t + 1 : ℕ) : ℤ)) :
    ¬ (q ∈ denominatorPrimes (cutJ p t b) ∧ p ∈ denominatorPrimes (cutJ q s c)) := by
  rintro ⟨oldDiv, newDiv⟩
  have oldSupport := dvd_support_of_j_den (by omega : 2 < q) htb.le (by omega) oldDiv
  have newSupport := dvd_support_of_j_den (by omega : 2 < p) hsc.le (by omega) newDiv
  obtain ⟨forward, _, upper⟩ := mutual_support_gap hp hq order ht htb hs hsc oldScale newScale
    oldSupport newSupport
  have gap : p + t + 1 ≤ q := by rcases forward with h | h <;> omega
  have a := primes_mono (show ((p + t + 1 : ℕ) : ℤ) ≤ q by exact_mod_cast gap)
  have bnd := total_mono (show (s : ℤ) ≤ (b : ℤ) + 1 by exact_mod_cast upper)
  omega

theorem distinct_denominator_primes {p q t b s c : ℕ}
    (hp : p.Prime) (hq : q.Prime) (order : p < q)
    (ht : 0 < t) (htb : t < b) (hs : 0 < s) (hsc : s < c)
    (oldScale : 4 * b < p) (newScale : 4 * c < q)
    (laterHit : primes q = total s)
    (growth : total ((b : ℤ) + 1) < primes ((p + t + 1 : ℕ) : ℤ)) :
    denominatorPrimes (cutJ p t b) ≠ denominatorPrimes (cutJ q s c) := by
  intro equal
  apply terminal_primes_distinguish hp hq order ht htb hs hsc oldScale newScale laterHit growth
  exact ⟨equal.symm ▸ terminal_in_j_den hq hs hsc newScale,
    equal ▸ terminal_in_j_den hp ht htb oldScale⟩

theorem known_den : (cutJ 11 7 9).den = 6819697217025 := by decide

theorem known_den_avoids_large_primes {q : ℕ} (prime : q.Prime) (large : 19 < q) :
    q ∉ denominatorPrimes (cutJ 11 7 9) := by
  rintro ⟨_, divides⟩
  rw [known_den, show (6819697217025 : ℕ) = 3^2 * 5^2 * 7^4 * 11^2 * 17^2 * 19^2 by decide] at divides
  simp only [prime.dvd_mul, or_assoc] at divides
  rcases divides with h | h | h | h | h | h
  all_goals
    have small := Nat.le_of_dvd (by decide) (prime.dvd_of_dvd_pow h)
    omega

#print axioms terminal_in_j_den
#print axioms cutJ_eq_mathlib_j
#print axioms terminal_primes_distinguish
#print axioms distinct_denominator_primes
#print axioms known_den

end OMA.S_mo_212985.DiscriminantSupport
