import BaseDaProva
import Mathlib.Tactic

namespace OMA.S_mo_212985.IntrinsicGCD

open Progress

private theorem center_square_coprime_eight (s : ℕ) :
    ((2 * s + 1) ^ 2).Coprime 8 := by
  have odd : Odd (2 * s + 1) := ⟨s, by omega⟩
  simpa using (((Nat.coprime_two_right.mpr odd).pow_left 2).pow_right 3)

/-- The two centered squares have the same gcd with the difference of the triangular values. -/
theorem centered_gcd {B t U : ℕ}
    (square : (2 * B + 1) ^ 2 = 8 * U + (2 * t + 1) ^ 2) :
    U.gcd ((2 * t + 1) ^ 2) = ((2 * B + 1).gcd (2 * t + 1)) ^ 2 ∧
    U.gcd ((2 * B + 1) ^ 2) = ((2 * B + 1).gcd (2 * t + 1)) ^ 2 := by
  let x := (2 * t + 1) ^ 2
  let y := (2 * B + 1) ^ 2
  change y = 8 * U + x at square
  have hx : x.Coprime 8 := center_square_coprime_eight t
  have hy : y.Coprime 8 := center_square_coprime_eight B
  have result : y.gcd x = ((2 * B + 1).gcd (2 * t + 1)) ^ 2 := Nat.pow_gcd_pow
  have difference : 8 * U = y - x := by omega
  have hxy : x ≤ y := by omega
  constructor
  · calc
      U.gcd x = (8 * U).gcd x :=
        (Nat.gcd_mul_right_left_of_gcd_eq_one hx.symm.gcd_eq_one).symm
      _ = y.gcd x := by rw [square, Nat.gcd_add_self_left]
      _ = _ := result
  · calc
      U.gcd y = (8 * U).gcd y :=
        (Nat.gcd_mul_right_left_of_gcd_eq_one hy.symm.gcd_eq_one).symm
      _ = x.gcd y := by rw [difference, Nat.gcd_self_sub_left hxy]
      _ = _ := by rw [Nat.gcd_comm x y, result]

/-- The odd centers have the same gcd as the two factors of the triangular difference. -/
theorem center_gcd_eq_gap_gcd {B t : ℕ} (ht : t ≤ B) :
    (2 * B + 1).gcd (2 * t + 1) = (B - t).gcd (B + t + 1) := by
  let d := (2 * B + 1).gcd (2 * t + 1)
  let g := (B - t).gcd (B + t + 1)
  change d = g
  apply Nat.dvd_antisymm
  · have db : d ∣ 2 * B + 1 := Nat.gcd_dvd_left _ _
    have dt : d ∣ 2 * t + 1 := Nat.gcd_dvd_right _ _
    have bo : Odd (2 * B + 1) := ⟨B, by omega⟩
    have dc : d.Coprime 2 := (Nat.coprime_two_right.mpr bo).of_dvd_left db
    have hdiff : d ∣ 2 * (B - t) := by
      rw [show 2 * (B - t) = (2 * B + 1) - (2 * t + 1) by omega]
      exact Nat.dvd_sub db dt
    have hsum : d ∣ 2 * (B + t + 1) := by
      rw [show 2 * (B + t + 1) = (2 * B + 1) + (2 * t + 1) by omega]
      exact Nat.dvd_add db dt
    exact Nat.dvd_gcd (dc.dvd_of_dvd_mul_left hdiff) (dc.dvd_of_dvd_mul_left hsum)
  · have gh : g ∣ B - t := Nat.gcd_dvd_left _ _
    have gJ : g ∣ B + t + 1 := Nat.gcd_dvd_right _ _
    apply Nat.dvd_gcd
    · rw [show 2 * B + 1 = (B + t + 1) + (B - t) by omega]
      exact Nat.dvd_add gJ gh
    · rw [show 2 * t + 1 = (B + t + 1) - (B - t) by omega]
      exact Nat.dvd_sub gJ gh

/-- The intrinsic gcd for the genuine filtered sums of a lower crossing. -/
theorem genuine_intrinsic_gcd {B t : ℕ}
    (hit : others (B : ℤ) = total (t : ℤ)) :
    let U := (primes (B : ℤ)).toNat
    let g := (B - t).gcd (B + t + 1)
    U.gcd ((2 * t + 1) ^ 2) = g ^ 2 ∧ U.gcd ((2 * B + 1) ^ 2) = g ^ 2 := by
  let U := (primes (B : ℤ)).toNat
  have hnonneg : 0 ≤ primes (B : ℤ) := by
    apply Finset.sum_nonneg
    intro z hz
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hz).1).1
    omega
  have hU : (U : ℤ) = primes (B : ℤ) := Int.toNat_of_nonneg hnonneg
  have sq : (2 * B + 1) ^ 2 = 8 * U + (2 * t + 1) ^ 2 := by
    apply Int.ofNat_inj.mp
    push_cast
    rw [hU]
    nlinarith only [twice_total B, twice_total t, partition (B : ℤ), hit]
  have ht : t ≤ B := by
    by_contra! h
    have lt : 2 * B + 1 < 2 * t + 1 := by omega
    have lhs := Nat.mul_lt_mul_of_pos_right lt (by omega : 0 < 2 * B + 1)
    have rhs := Nat.mul_le_mul_left (2 * t + 1) (Nat.le_of_lt lt)
    have contra : (2 * B + 1) ^ 2 < (2 * t + 1) ^ 2 := by
      simpa only [pow_two, Nat.mul_comm (2 * t + 1) (2 * B + 1)] using lhs.trans_le rhs
    omega
  simpa only [center_gcd_eq_gap_gcd ht] using centered_gcd sq

#print axioms centered_gcd
#print axioms center_gcd_eq_gap_gcd
#print axioms genuine_intrinsic_gcd

end OMA.S_mo_212985.IntrinsicGCD
