import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

namespace OMA.S_mo_212985.MinimalTriangleIndices

/-- Twice the triangular polynomial, evaluated on signed indices. -/
def twiceTriangle (n : ℤ) : ℤ := n * (n + 1)

/-- The doubled change in the excess for a lift by `j` near the modulus. -/
def twiceCorrection (alpha j : ℤ) : ℤ := 2 * alpha * j - twiceTriangle j

private theorem correction_bound {alpha j M : ℤ} (ha : 0 ≤ alpha)
    (hM : 0 ≤ M) (hj : |j| ≤ M) :
    |twiceCorrection alpha j| ≤ 2 * M * alpha + M * (M + 1) := by
  have next : |j + 1| ≤ M + 1 := by
    calc
      |j + 1| ≤ |j| + |(1 : ℤ)| := abs_add_le j 1
      _ ≤ M + 1 := by simp only [abs_one]; omega
  have linear : |2 * alpha * j| ≤ 2 * M * alpha := by
    rw [abs_mul, abs_of_nonneg (by omega : 0 ≤ 2 * alpha)]
    calc
      2 * alpha * |j| ≤ 2 * alpha * M := mul_le_mul_of_nonneg_left hj (by omega)
      _ = 2 * M * alpha := by ring
  have quadratic : |j * (j + 1)| ≤ M * (M + 1) := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hj (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left next hM)
  calc
    |twiceCorrection alpha j| ≤ |2 * alpha * j| + |j * (j + 1)| := by
      simpa only [twiceCorrection, twiceTriangle, sub_eq_add_neg, abs_neg] using
        abs_add_le (2 * alpha * j) (-(j * (j + 1)))
    _ ≤ _ := add_le_add linear quadratic

/-- There are only two ways to lift a centered doubled remainder into the
positive interval. -/
private theorem doubled_representative {z c r : ℤ}
    (hz₀ : 0 ≤ z) (hz : z < 2 * r) (hc : |c| < r)
    (modulo : z ≡ c [ZMOD (2 * r)]) :
    (0 ≤ c ∧ z = c) ∨ (c < 0 ∧ z = 2 * r + c) := by
  have bounds := abs_lt.mp hc
  unfold Int.ModEq at modulo
  rw [Int.emod_eq_of_lt hz₀ hz] at modulo
  by_cases sign : 0 ≤ c
  · rw [Int.emod_eq_of_lt sign (by omega : c < 2 * r)] at modulo
    exact Or.inl ⟨sign, modulo⟩
  · rw [← Int.add_emod_right c (2 * r),
      Int.emod_eq_of_lt (by omega : 0 ≤ c + 2 * r) (by omega : c + 2 * r < 2 * r)] at modulo
    exact Or.inr ⟨by omega, by omega⟩

private theorem eq_zero_of_abs_mul_lt {x D : ℤ} (Dpos : 0 < D)
    (bound : |x * D| < D) : x = 0 := by
  rw [abs_mul, abs_of_pos Dpos] at bound
  by_contra nonzero
  have xpos := abs_pos.mpr nonzero
  have xone : 1 ≤ |x| := by omega
  have large := mul_le_mul_of_nonneg_right xone Dpos.le
  rw [one_mul] at large
  exact (not_lt_of_ge large) bound

/-- Two doubled congruences in the upper strip force the excess and both
displacements to vanish. The congruences apply to the reflected minimal
triangular indices, but this arithmetic statement needs neither primality
nor minimality once the lifts are given. -/
theorem upper_indices_rigid {q s A M e j k : ℤ}
    (order : q < s) (upper_index : A < q) (e_nonneg : 0 ≤ e) (e_lt : e < A)
    (j_bound : |j| ≤ M) (k_bound : |k| ≤ M)
    (strip : 2 * M * (s - A) + M * (M + 1) < q)
    (separation : 2 * (s - q) * (M + 1) < 2 * (q - A) - 2 * M - 1)
    (q_remainder : 2 * e ≡ twiceCorrection (q - A) j [ZMOD (2 * q)])
    (s_remainder : 2 * e ≡ twiceCorrection (s - A) k [ZMOD (2 * s)]) :
    e = 0 ∧ j = 0 ∧ k = 0 := by
  have Mpos := (abs_nonneg j).trans j_bound
  have q_correction : |twiceCorrection (q - A) j| < q := by
    apply (correction_bound (by omega) Mpos j_bound).trans_lt
    exact (add_le_add (mul_le_mul_of_nonneg_left (by omega : q - A ≤ s - A)
      (by omega : 0 ≤ 2 * M)) le_rfl).trans_lt strip
  have s_correction := (correction_bound (by omega : 0 ≤ s - A) Mpos k_bound).trans_lt strip
  let D := 2 * (q - A) - j - k - 1
  have Dbase : 2 * (q - A) - 2 * M - 1 ≤ D := by
    have hj := (le_abs_self j).trans j_bound
    have hk := (le_abs_self k).trans k_bound
    dsimp [D]
    omega
  have Dgap := separation.trans_le Dbase
  have Dpos := (mul_nonneg (by omega : 0 ≤ 2 * (s - q)) (by omega : 0 ≤ M + 1)).trans_lt Dgap
  have coincide (b : ℤ) (hb : |b| ≤ M + 1) (eqn : (j - k) * D = 2 * (s - q) * b) :
      j = k := by
    have small : |(j - k) * D| < D := by
      rw [eqn, abs_mul, abs_of_nonneg (by omega : 0 ≤ 2 * (s - q))]
      exact (mul_le_mul_of_nonneg_left hb (by omega)).trans_lt Dgap
    exact sub_eq_zero.mp (eq_zero_of_abs_mul_lt Dpos small)
  have cross : (j - k) * D =
      twiceCorrection (q - A) j - twiceCorrection (s - A) k + 2 * (s - q) * k := by
    dsimp [D, twiceCorrection, twiceTriangle]
    ring
  have q_cases := doubled_representative (by omega : 0 ≤ 2 * e)
    (by omega : 2 * e < 2 * q) q_correction q_remainder
  have s_cases := doubled_representative (by omega : 0 ≤ 2 * e)
    (by omega : 2 * e < 2 * s) (s_correction.trans order) s_remainder
  have q_magnitude := abs_lt.mp q_correction
  have s_magnitude := abs_lt.mp s_correction
  rcases q_cases with ⟨_, eqQ⟩ | ⟨_, eqQ⟩ <;>
    rcases s_cases with ⟨_, eqS⟩ | ⟨_, eqS⟩
  · have product : (j - k) * D = 2 * (s - q) * k := by rw [cross, ← eqQ, ← eqS]; simp
    have same := coincide k (by omega) product
    have zero_product : 2 * (s - q) * k = 0 := by simpa [same] using product.symm
    have k_zero := (mul_eq_zero.mp zero_product).resolve_left (by omega)
    have j_zero := same.trans k_zero
    rw [j_zero] at eqQ
    simp [twiceCorrection, twiceTriangle] at eqQ
    exact ⟨by omega, j_zero, k_zero⟩
  · omega
  · omega
  · have diff : twiceCorrection (q - A) j - twiceCorrection (s - A) k = 2 * (s - q) := by
      omega
    have product : (j - k) * D = 2 * (s - q) * (k + 1) := by rw [cross, diff]; ring
    have plus_bound : |k + 1| ≤ M + 1 := by
      have h := abs_add_le k (1 : ℤ)
      simp only [abs_one] at h
      omega
    have same := coincide (k + 1) plus_bound product
    have zero_product : 2 * (s - q) * (k + 1) = 0 := by simpa [same] using product.symm
    have zero := (mul_eq_zero.mp zero_product).resolve_left (by omega)
    have j_neg : j = -1 := by omega
    rw [j_neg] at eqQ
    simp [twiceCorrection, twiceTriangle] at eqQ
    omega

/-- The doubled triangular polynomial is unchanged modulo twice an odd
modulus when the triangular index is reflected. -/
theorem twiceTriangle_reflection {r i : ℤ} (odd : ∃ m : ℤ, r = 2 * m + 1) :
    twiceTriangle (r - 1 - i) ≡ twiceTriangle i [ZMOD (2 * r)] := by
  obtain ⟨m, rfl⟩ := odd
  apply Int.modEq_iff_dvd.mpr
  refine ⟨i - m, ?_⟩
  unfold twiceTriangle
  ring

/-- Apply the rigidity theorem directly to two triangular-index lifts. -/
theorem upper_indices_rigid_of_lifts {q s A M e j k Y : ℤ}
    (order : q < s) (upper_index : A < q) (e_nonneg : 0 ≤ e) (e_lt : e < A)
    (j_bound : |j| ≤ M) (k_bound : |k| ≤ M)
    (strip : 2 * M * (s - A) + M * (M + 1) < q)
    (separation : 2 * (s - q) * (M + 1) < 2 * (q - A) - 2 * M - 1)
    (excess : 2 * e = twiceTriangle A - 2 * Y)
    (q_lift : twiceTriangle (A + j) ≡ 2 * Y [ZMOD (2 * q)])
    (s_lift : twiceTriangle (A + k) ≡ 2 * Y [ZMOD (2 * s)]) :
    e = 0 ∧ j = 0 ∧ k = 0 := by
  have remainder {r a : ℤ} (lift : twiceTriangle (A + a) ≡ 2 * Y [ZMOD (2 * r)]) :
      2 * e ≡ twiceCorrection (r - A) a [ZMOD (2 * r)] := by
    rw [excess]
    apply (lift.symm.sub_left (twiceTriangle A)).trans
    apply Int.modEq_iff_dvd.mpr
    refine ⟨a, ?_⟩
    unfold twiceCorrection twiceTriangle
    ring
  exact upper_indices_rigid order upper_index e_nonneg e_lt j_bound k_bound strip separation
    (remainder q_lift) (remainder s_lift)

#print axioms upper_indices_rigid
#print axioms twiceTriangle_reflection
#print axioms upper_indices_rigid_of_lifts

end OMA.S_mo_212985.MinimalTriangleIndices
