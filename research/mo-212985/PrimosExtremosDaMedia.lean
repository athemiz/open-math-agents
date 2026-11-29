import Mathlib.Data.Nat.Prime.Basic
import Lean.Elab.Tactic.Omega

namespace OMA.S_mo_212985.PrimeBlockMean

/-- For an odd-prime block the identity is `2 * K = m * (p + r) - 2 * S`.
If its mean lies strictly between `p/2` and `(p+r)/2` and its count is
less than `r`, at most one of the two distinct endpoint primes divides `S * K`. -/
theorem endpoint_product_not_dvd {r p m S K : ℕ}
    (hr : Nat.Prime r) (hp : Nat.Prime p) (order : r < p) (count : m < r)
    (midpoint : 2 * K + 2 * S = m * (p + r)) (above_half : m * p < 2 * S)
    (deficit : 0 < K) : ¬ p * r ∣ S * K := by
  rw [Nat.mul_add] at midpoint
  have nonzero : p ≠ r := ne_of_gt order
  have top : m * p < p * r := by
    rw [Nat.mul_comm p r]
    exact Nat.mul_lt_mul_of_pos_right count hp.pos
  have bottom : m * r < p * r := Nat.mul_lt_mul_of_pos_right (count.trans order) hr.pos
  have Spos : 0 < S := by omega
  have Slt : S < p * r := by omega
  have Klt : K < p * r := by omega
  have small : m * r ≤ m * p := Nat.mul_le_mul_left m order.le
  have edgeP : 2 * S - m * p = m * r - 2 * K := by omega
  have edgeR : 2 * S - m * r = m * p - 2 * K := by omega
  intro both
  have dp : p ∣ S * K := (dvd_mul_right p r).trans both
  have dr : r ∣ S * K := (dvd_mul_left r p).trans both
  rcases hp.dvd_mul.mp dp with hps | hpk <;> rcases hr.dvd_mul.mp dr with hrs | hrk
  · exact (Nat.not_le_of_gt Slt) (Nat.le_of_dvd Spos (hp.dvd_mul_of_dvd_ne nonzero hr hps hrs))
  · have pd : p ∣ 2 * S - m * p :=
      Nat.dvd_sub (dvd_mul_of_dvd_right hps 2) (dvd_mul_left p m)
    have rd : r ∣ 2 * S - m * p := by
      rw [edgeP]
      exact Nat.dvd_sub (dvd_mul_left r m) (dvd_mul_of_dvd_right hrk 2)
    exact (Nat.not_le_of_gt (show 2 * S - m * p < p * r by omega))
      (Nat.le_of_dvd (by omega) (hp.dvd_mul_of_dvd_ne nonzero hr pd rd))
  · have pd : p ∣ 2 * S - m * r := by
      rw [edgeR]
      exact Nat.dvd_sub (dvd_mul_left p m) (dvd_mul_of_dvd_right hpk 2)
    have rd : r ∣ 2 * S - m * r :=
      Nat.dvd_sub (dvd_mul_of_dvd_right hrs 2) (dvd_mul_left r m)
    exact (Nat.not_le_of_gt (show 2 * S - m * r < p * r by omega))
      (Nat.le_of_dvd (by omega) (hp.dvd_mul_of_dvd_ne nonzero hr pd rd))
  · exact (Nat.not_le_of_gt Klt) (Nat.le_of_dvd deficit (hp.dvd_mul_of_dvd_ne nonzero hr hpk hrk))

#print axioms endpoint_product_not_dvd

end OMA.S_mo_212985.PrimeBlockMean
