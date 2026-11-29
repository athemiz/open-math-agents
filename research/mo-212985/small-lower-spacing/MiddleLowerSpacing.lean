import FiniteChebyshev
import WheelLowerIndex
import GenuinePairSpacing
import PrimeHistoryData

namespace OMA.S_mo_212985.MiddleLowerSpacing

open Progress FourthMeissel

private theorem increasing : Monotone primePrefix := by
  intro a b h
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro q member
    obtain ⟨le, prime⟩ := Nat.mem_primesLE.mp member
    exact Nat.mem_primesLE.mpr ⟨le.trans h, prime⟩
  · intros; positivity

private theorem cut_order {b t : ℕ} (large : 2 ≤ b)
    (joint : total (t : ℤ) = others (b : ℤ)) : t < b := by
  have z := increasing large
  have base : primePrefix 2 = 2 := by decide
  have mass : 0 < primes (b : ℤ) := by
    rw [← cast_primePrefix]
    rw [base] at z
    omega
  by_contra! order
  have le : (b : ℤ) ≤ t := by exact_mod_cast order
  have pair := mul_le_mul le (show (b : ℤ)+1 ≤ t+1 by omega)
    (by positivity : (0:ℤ) ≤ b+1) (Int.natCast_nonneg t)
  linarith only [mass, partition (b : ℤ), twice_total t, twice_total b, joint, pair]

private theorem terminal_le {b t p m : ℕ} (prime : p.Prime)
    (joint : total (t : ℤ) = others (b : ℤ)) (cross : primes (p : ℤ)-p < total (t : ℤ))
    (heavy : (b:ℝ)*(b+1)/2 < ∑ q ∈ m.primesLE, (q:ℝ)) : p ≤ m := by
  by_contra! after
  have mono := increasing (show m ≤ p-1 by omega)
  have step := PrimeHistory.primePrefix_before prime
  have below : (primePrefix m : ℤ) ≤ primes (p : ℤ) - p := by
    rw [← cast_primePrefix]
    omega
  have re : (∑ q ∈ m.primesLE, (q:ℝ)) = (primePrefix m : ℝ) := by simp [primePrefix]
  rw [re] at heavy
  have intHeavy : (b:ℤ)*(b+1) < 2*(primePrefix m : ℤ) := by
    exact_mod_cast (by linarith : (b:ℝ)*(b+1) < 2*(primePrefix m : ℝ))
  have positive : 0 ≤ primes (b : ℤ) := by rw [← cast_primePrefix]; positivity
  linarith only [intHeavy, twice_total b, positive, partition (b : ℤ), below, cross, joint]

theorem no_second {t t' b b' p : ℕ} (minB : 1000 ≤ b) (maxB : b ≤ 400000000)
    (prime : p.Prime) (first : total (t : ℤ) = others (b : ℤ))
    (second : total (t' : ℤ) = others (b' : ℤ))
    (cross : primes (p : ℤ)-p < total (t : ℤ)) (before : total (t' : ℤ) ≤ primes (p : ℤ)) :
    total (t' : ℤ) ≤ total (t : ℤ) := by
  by_contra! rising
  obtain ⟨d, _, width, forced⟩ := GenuinePairSpacing.necessary_gap (by omega)
    (cut_order (by omega) first) first second rising
  have short : (d:ℤ)*((b:ℤ)+1) < p := by omega
  by_cases small : b ≤ 1000000
  · have cap := terminal_le prime first cross (FiniteChebyshev.mass_at_eight minB small)
    have root := LowerPairSpacing.WheelLowerIndex.lower_index_88 minB first
    have few : d ≤ 7 := by
      by_contra! many
      have m := mul_le_mul_of_nonneg_right (show (8:ℤ) ≤ d by omega)
        (show 0 ≤ (b:ℤ)+1 by positivity)
      omega
    interval_cases d <;> norm_num at forced <;> omega
  · have start : 1000000 ≤ b := by omega
    have cap := terminal_le prime first cross (FiniteChebyshev.mass_at_nine start maxB)
    have root := LowerPairSpacing.WheelLowerIndex.lower_index_889 start first
    have few : d ≤ 8 := by
      by_contra! many
      have m := mul_le_mul_of_nonneg_right (show (9:ℤ) ≤ d by omega)
        (show 0 ≤ (b:ℤ)+1 by positivity)
      omega
    interval_cases d <;> norm_num at forced <;> omega

#print axioms no_second

end OMA.S_mo_212985.MiddleLowerSpacing
