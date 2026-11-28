import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace OMA.S_mo_212985.FourSquareDescent

def halfSum (r s : ℚ) : ℚ := (r + s) / 2

def quarterSquareDifference (r s : ℚ) : ℚ := (s^2 - r^2) / 4

/-- Pair the three roots to obtain a point on the corresponding cubic. -/
theorem three_pair_sums (r_i r_j r_k : ℚ) :
    let s_ij := halfSum r_i r_j
    let s_ik := halfSum r_i r_k
    let s_jk := halfSum r_j r_k
    let X := s_ij * s_ik
    let a := quarterSquareDifference r_i r_j
    let b := quarterSquareDifference r_i r_k
    X + a = s_ij * s_jk ∧ X + b = s_ik * s_jk ∧
      X * (X + a) * (X + b) = (s_ij * s_ik * s_jk)^2 := by
  intro s_ij s_ik s_jk X a b
  have shift_a : X + a = s_ij * s_jk := by
    dsimp [X, a, s_ij, s_ik, s_jk, halfSum, quarterSquareDifference]
    ring
  have shift_b : X + b = s_ik * s_jk := by
    dsimp [X, b, s_ij, s_ik, s_jk, halfSum, quarterSquareDifference]
    ring
  refine ⟨shift_a, shift_b, ?_⟩
  rw [shift_a, shift_b]
  change s_ij * s_ik * (s_ij * s_jk) * (s_ik * s_jk) = _
  ring

/-- Congruent odd integer roots have an odd integer half sum. -/
theorem half_sum_odd_of_mod_four {r s : ℤ} (odd_r : Odd r) (same : r ≡ s [ZMOD 4]) :
    ∃ m : ℤ, Odd m ∧ halfSum (r : ℚ) (s : ℚ) = (m : ℚ) := by
  obtain ⟨u, hu⟩ := odd_r
  obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp same
  refine ⟨r + 2 * q, ⟨u + q, by omega⟩, ?_⟩
  have cast : (s : ℚ) - (r : ℚ) = 4 * (q : ℚ) := by exact_mod_cast hq
  unfold halfSum
  push_cast
  linarith only [cast]

/-- The odd half sum criterion extends to rationals with odd denominators,
where congruence modulo four is tested after cross multiplication. -/
theorem rational_half_sum_odd_of_mod_four {r s m n : ℤ} (odd_r : Odd r)
    (odd_m : Odd m) (odd_n : Odd n) (same : r*n ≡ s*m [ZMOD 4]) :
    ∃ u v : ℤ, Odd u ∧ Odd v ∧ halfSum ((r : ℚ)/m) ((s : ℚ)/n) = (u : ℚ)/v := by
  obtain ⟨u, u_odd, u_eq⟩ := half_sum_odd_of_mod_four (Int.odd_mul.mpr ⟨odd_r, odd_n⟩) same
  have m_int : m ≠ 0 := by rintro rfl; simp at odd_m
  have n_int : n ≠ 0 := by rintro rfl; simp at odd_n
  have m_ne : (m : ℚ) ≠ 0 := Int.cast_ne_zero.mpr m_int
  have n_ne : (n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr n_int
  refine ⟨u, m*n, u_odd, Int.odd_mul.mpr ⟨odd_m, odd_n⟩, ?_⟩
  rw [← u_eq]
  unfold halfSum
  push_cast
  field_simp [m_ne, n_ne]

/-- The two square shifts attached to a point of the cubic. -/
theorem square_shift_identities (X a b Y : ℚ) (curve : Y^2 = X * (X + a) * (X + b)) :
    (X^2 - a*b)^2 + 4*a*Y^2 = (X^2 + 2*a*X + a*b)^2 ∧
      (X^2 - a*b)^2 + 4*b*Y^2 = (X^2 + 2*b*X + a*b)^2 := by
  rw [curve]
  constructor <;> ring

/-- Away from zero in the second coordinate, the square shifts reconstruct
the three roots and their original paired products. -/
theorem reconstruct_roots (X a b Y : ℚ) (nonzero : Y ≠ 0)
    (curve : Y^2 = X * (X + a) * (X + b)) :
    let r_i := (X^2 - a*b) / Y
    let r_j := (X^2 + 2*a*X + a*b) / Y
    let r_k := (X^2 + 2*b*X + a*b) / Y
    quarterSquareDifference r_i r_j = a ∧ quarterSquareDifference r_i r_k = b ∧
      halfSum r_i r_j * halfSum r_i r_k = X ∧
      halfSum r_i r_j * halfSum r_i r_k * halfSum r_j r_k = Y := by
  intro r_i r_j r_k
  obtain ⟨a_shift, b_shift⟩ := square_shift_identities X a b Y curve
  have ij : halfSum r_i r_j = X * (X + a) / Y := by
    dsimp [halfSum, r_i, r_j]
    field_simp [nonzero]
    ring
  have ik : halfSum r_i r_k = X * (X + b) / Y := by
    dsimp [halfSum, r_i, r_k]
    field_simp [nonzero]
    ring
  have jk : halfSum r_j r_k = (X + a) * (X + b) / Y := by
    dsimp [halfSum, r_j, r_k]
    field_simp [nonzero]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp [quarterSquareDifference, r_i, r_j]
    field_simp [nonzero]
    nlinarith only [a_shift]
  · dsimp [quarterSquareDifference, r_i, r_k]
    field_simp [nonzero]
    nlinarith only [b_shift]
  · rw [ij, ik]
    calc
      _ = X * (X * (X + a) * (X + b)) / Y^2 := by
        field_simp [nonzero]
      _ = X := by rw [← curve]; field_simp [nonzero]
  · rw [ij, ik, jk]
    calc
      _ = (X * (X + a) * (X + b))^2 / Y^3 := by
        field_simp [nonzero]
      _ = Y := by rw [← curve]; field_simp [nonzero]

theorem anchor_half_sum (p : ℕ) :
    halfSum 1 (-(2 * (p : ℚ) + 1)) = -(p : ℚ) := by
  unfold halfSum
  ring

theorem anchor_mod_four {p : ℕ} (odd_p : Odd p) : (1 : ℤ) ≡ -(2 * (p : ℤ) + 1) [ZMOD 4] := by
  obtain ⟨k, hk⟩ := odd_p
  have cast : (p : ℤ) = 2 * (k : ℤ) + 1 := by exact_mod_cast hk
  apply Int.modEq_iff_dvd.mpr
  exact ⟨-(k : ℤ) - 1, by omega⟩

private theorem residue_five :
    ∀ w m n : ZMod 5, w^2 = 2 * m^2 * n^2 → w = 0 ∧ (m = 0 ∨ n = 0) := by
  decide

private theorem not_dvd_unit_mul_pow {c v : ℤ} (c_unit : ¬ (5 : ℤ) ∣ c)
    (v_unit : ¬ (5 : ℤ) ∣ v) : ¬ (5 : ℤ) ∣ c * v^4 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro dvd
  have c_ne : (c : ZMod 5) ≠ 0 :=
    fun zero => c_unit ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp zero)
  have v_ne : (v : ZMod 5) ≠ 0 :=
    fun zero => v_unit ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp zero)
  have zero := (ZMod.intCast_zmod_eq_zero_iff_dvd (c * v^4) 5).mpr dvd
  push_cast at zero
  exact (mul_ne_zero c_ne (pow_ne_zero _ v_ne)) zero

/-- The place at five excludes the primitive quartic when the outer
coefficients each contain exactly one factor of five. -/
theorem quartic_1327_at_five {c d m n w : ℤ} (c_unit : ¬ (5 : ℤ) ∣ c)
    (d_unit : ¬ (5 : ℤ) ∣ d) (primitive : ¬ ((5 : ℤ) ∣ m ∧ (5 : ℤ) ∣ n))
    (quartic : w^2 = (5*c)*m^4 - 92493*m^2*n^2 + (5*d)*n^4) : False := by
  have mod_five : (w : ZMod 5)^2 = 2 * (m : ZMod 5)^2 * (n : ZMod 5)^2 := by
    have cast := congrArg (fun x : ℤ => (x : ZMod 5)) quartic
    push_cast at cast
    have five : (5 : ZMod 5) = 0 := by decide
    have coefficient : (92493 : ZMod 5) = -(2 : ZMod 5) := by decide
    rw [five, coefficient] at cast
    simpa only [zero_mul, zero_sub, add_zero, neg_mul, neg_neg] using cast
  obtain ⟨w_zero, cases_mn⟩ := residue_five _ _ _ mod_five
  obtain ⟨W, w_eq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd w 5).mp w_zero
  have w_factor : w = 5 * W := w_eq
  rw [w_factor] at quartic
  rcases cases_mn with m_zero | n_zero
  · have m_dvd := (ZMod.intCast_zmod_eq_zero_iff_dvd m 5).mp m_zero
    have n_unit : ¬ (5 : ℤ) ∣ n := fun hd => primitive ⟨m_dvd, hd⟩
    obtain ⟨M, m_eq⟩ := m_dvd
    have m_factor : m = 5 * M := m_eq
    rw [m_factor] at quartic
    exact not_dvd_unit_mul_pow d_unit n_unit
      ⟨W^2 - 125*c*M^4 + 92493*M^2*n^2, by
        apply mul_left_cancel₀ (show (5 : ℤ) ≠ 0 by decide)
        linear_combination -quartic⟩
  · have n_dvd := (ZMod.intCast_zmod_eq_zero_iff_dvd n 5).mp n_zero
    have m_unit : ¬ (5 : ℤ) ∣ m := fun hd => primitive ⟨hd, n_dvd⟩
    obtain ⟨N, n_eq⟩ := n_dvd
    have n_factor : n = 5 * N := n_eq
    rw [n_factor] at quartic
    exact not_dvd_unit_mul_pow c_unit m_unit
      ⟨W^2 - 125*d*N^4 + 92493*m^2*N^2, by
        apply mul_left_cancel₀ (show (5 : ℤ) ≠ 0 by decide)
        linear_combination -quartic⟩

end OMA.S_mo_212985.FourSquareDescent

#print axioms OMA.S_mo_212985.FourSquareDescent.three_pair_sums
#print axioms OMA.S_mo_212985.FourSquareDescent.half_sum_odd_of_mod_four
#print axioms OMA.S_mo_212985.FourSquareDescent.rational_half_sum_odd_of_mod_four
#print axioms OMA.S_mo_212985.FourSquareDescent.square_shift_identities
#print axioms OMA.S_mo_212985.FourSquareDescent.reconstruct_roots
#print axioms OMA.S_mo_212985.FourSquareDescent.anchor_half_sum
#print axioms OMA.S_mo_212985.FourSquareDescent.anchor_mod_four
#print axioms OMA.S_mo_212985.FourSquareDescent.quartic_1327_at_five
