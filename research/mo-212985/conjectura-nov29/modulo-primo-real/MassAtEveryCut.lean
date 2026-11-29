import CotaPonderadaDosPrimos
import Mathlib.Analysis.Complex.ExponentialBounds

namespace OMA.S_mo_212985.GenuineModulus

open Progress Finset

def mass (b : ℕ) : ℕ := ∑ p ∈ Nat.primesLE b, p

theorem official_mass (b : ℕ) : primes (b : ℤ) = (mass b : ℤ) := by
  rw [TerminalPrimePower.primes_eq_sum_primesLE]
  simp [mass]

private theorem count_square (s : Finset ℕ) :
    (s.card : ℝ)^2 ≤ 2 * (∑ p ∈ s, (p : ℝ)) + s.card := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    have h : a ∉ s := fun hm => (lt_irrefl a) (hlt a hm)
    have hc : s.card ≤ a := by
      simpa using Finset.card_le_card
        (show s ⊆ Finset.range a from fun p hp => Finset.mem_range.mpr (hlt p hp))
    have hc' : (s.card : ℝ) ≤ a := by exact_mod_cast hc
    rw [Finset.card_insert_of_notMem h, Finset.sum_insert h]
    push_cast
    nlinarith

private theorem count_above_four_roots (b : ℕ) (hb : 4096 ≤ b) :
    4 * Real.sqrt (b : ℝ) ≤ (Nat.primeCounting b : ℝ) := by
  let v := Real.sqrt (b : ℝ)
  have hb' : (4096 : ℝ) ≤ b := by exact_mod_cast hb
  have hv2 : v ^ 2 = (b : ℝ) := Real.sq_sqrt (by positivity)
  have hv0 : 0 ≤ v := Real.sqrt_nonneg _
  have hv : 64 ≤ v := by nlinarith [sq_nonneg (v-64)]
  have hpos : 0 < v := by linarith
  have hlog2 := Real.log_two_lt_d9
  have hlo2 := Real.log_two_gt_d9
  have hscaled := Real.log_le_sub_one_of_pos (show 0 < v / 64 by positivity)
  rw [Real.log_div hpos.ne' (by norm_num),
      show (64 : ℝ) = 2^6 by norm_num, Real.log_pow] at hscaled
  norm_num at hscaled
  have hlog : Real.log (b : ℝ) ≤ 3*v/20 := by
    rw [← hv2, Real.log_pow]
    norm_num
    linarith
  have hlogsucc : Real.log ((b : ℝ)+1) ≤ Real.log 2 + Real.log (b : ℝ) := by
    rw [← Real.log_mul (by norm_num) (by linarith : (b : ℝ) ≠ 0)]
    exact Real.log_le_log (by positivity) (by linarith)
  have hlogb : 0 < Real.log (b : ℝ) := Real.log_pos (by linarith)
  have hpi := (div_le_iff₀ hlogb).mp (Chebyshev.pi_ge b)
  apply (le_of_mul_le_mul_right (a := Real.log (b : ℝ)) ?_ hlogb)
  have hroot := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 4*v by positivity)
  have hmain := mul_le_mul_of_nonneg_left
    (show (13:ℝ)/20 ≤ Real.log 2 by linarith) (show 0 ≤ (b : ℝ) by positivity)
  have hg := mul_nonneg (show 0 ≤ v by positivity) (show 0 ≤ v-64 by linarith)
  change 4*v * Real.log (b : ℝ) ≤ _
  nlinarith only [hroot, hv2, hlogsucc, hlog, hpi, hmain, hlog2, hg, hv]

private theorem mass_large {b : ℕ} (hb : 4096 ≤ b) : 4*b < mass b := by
  have hc := count_square (Nat.primesLE b)
  rw [Nat.primesLE_card_eq_primeCounting] at hc
  have hm : (∑ p ∈ Nat.primesLE b, (p : ℝ)) = (mass b : ℝ) := by simp [mass]
  rw [hm] at hc
  have hr := count_above_four_roots b hb
  have hroot := Real.sq_sqrt (show 0 ≤ (b : ℝ) by positivity)
  have hsq := pow_le_pow_left₀ (show 0 ≤ 4 * Real.sqrt (b : ℝ) by positivity) hr 2
  have hn : (4096 : ℝ) ≤ b := by exact_mod_cast hb
  have hcount : 3 ≤ (Nat.primeCounting b : ℝ) := by
    have hg : 1 ≤ Real.sqrt (b : ℝ) := (Real.one_le_sqrt).mpr (by linarith)
    linarith
  have hlin := mul_nonneg (show 0 ≤ (Nat.primeCounting b : ℝ) by positivity)
    (show 0 ≤ (Nat.primeCounting b : ℝ)-3 by linarith)
  have done : 4 * (b : ℝ) < (mass b : ℝ) := by nlinarith only [hsq, hc, hroot, hlin, hn]
  exact_mod_cast done

private theorem mass_mono : Monotone mass := by
  intro a b hab
  unfold mass
  apply Finset.sum_le_sum_of_subset
  intro p hp
  obtain ⟨below, pr⟩ := Nat.mem_primesLE.mp hp
  exact Nat.mem_primesLE.mpr ⟨below.trans hab, pr⟩

/-- The true lower prime sum already exceeds four endpoint lengths from 64 on. -/
theorem mass_gt_four_mul (b : ℕ) (hb : 64 ≤ b) : 4*b < mass b := by
  by_cases large : 4096 ≤ b
  · exact mass_large large
  by_cases s₁ : b < 125
  · have := mass_mono hb
    have : 500 ≤ mass 64 := by decide +kernel
    omega
  by_cases s₂ : b < 256
  · have := mass_mono (Nat.le_of_not_gt s₁)
    have : 1024 ≤ mass 125 := by decide +kernel
    omega
  by_cases s₃ : b < 512
  · have := mass_mono (Nat.le_of_not_gt s₂)
    have : 2048 ≤ mass 256 := by decide +kernel
    omega
  have := mass_mono (Nat.le_of_not_gt s₃)
  have : 16384 ≤ mass 512 := by decide +kernel
  omega

#print axioms mass_gt_four_mul

end OMA.S_mo_212985.GenuineModulus
