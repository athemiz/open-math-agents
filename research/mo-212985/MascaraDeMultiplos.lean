import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Bitwise

namespace OMA.S_mo_212985.BitSieve

/-- A bit mask for the first `k` nonnegative multiples of `q`. -/
def multipleMask (q k : ℕ) : ℕ :=
  ((1 <<< (q * k)) - 1) / ((1 <<< q) - 1)

private theorem multipleMask_eq_sum {q : ℕ} (hq : 0 < q) (k : ℕ) :
    multipleMask q k = ∑ j ∈ Finset.range k, (2 ^ q) ^ j := by
  have hpow : 1 < (2 : ℕ) ^ q := Nat.one_lt_two_pow (Nat.ne_of_gt hq)
  rw [multipleMask, Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, one_mul, pow_mul,
    ← Nat.geomSum_eq hpow k]

private theorem multipleMask_succ {q : ℕ} (hq : 0 < q) (k : ℕ) :
    multipleMask q (k + 1) = (multipleMask q k <<< q) ||| 1 := by
  rw [multipleMask_eq_sum hq (k + 1), geom_sum_succ, ← multipleMask_eq_sum hq k,
    Nat.mul_comm (2 ^ q), ← Nat.shiftLeft_eq]
  exact Nat.shiftLeft_add_eq_or_of_lt (Nat.one_lt_two_pow (Nat.ne_of_gt hq)) _

theorem testBit_multipleMask {q k i : ℕ} (hq : 0 < q) :
    (multipleMask q k).testBit i = decide (i < q * k ∧ q ∣ i) := by
  induction k generalizing i with
  | zero => simp [multipleMask]
  | succ k ih =>
    have hOne : (1 : ℕ).testBit i = decide (i = 0) := by
      simpa using Nat.testBit_bool_toNat true i
    rw [multipleMask_succ hq, Nat.testBit_or, Nat.testBit_shiftLeft, ih, hOne]
    by_cases h : q ≤ i
    · have hi : i ≠ 0 := by omega
      have hlt : i - q < q * k ↔ i < q * (k + 1) := by
        rw [Nat.mul_succ]
        omega
      have hdvd : q ∣ i - q ↔ q ∣ i := by
        simpa only [Nat.add_sub_of_le h] using
          (Nat.dvd_add_iff_right (n := i - q) (dvd_refl q))
      simp [h, hi, hlt, hdvd]
    · by_cases hi : i = 0
      · subst i
        have hbound : 0 < q * (k + 1) := Nat.mul_pos hq (Nat.succ_pos k)
        simp [h, hbound]
      · have hndvd : ¬ q ∣ i := fun hdvd => h (Nat.le_of_dvd (Nat.pos_of_ne_zero hi) hdvd)
        simp [h, hi, hndvd]

end OMA.S_mo_212985.BitSieve
