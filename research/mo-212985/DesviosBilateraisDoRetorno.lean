import RetornoSimultaneoDeDirichlet
import BaseDaProva

namespace OMA.S_mo_212985.BilateralReturn

/-- Signed triangular curvature. -/
def H (v : ℤ) : ℤ := v * (v + 1) / 2

theorem twice_H (v : ℤ) : 2 * H v = v * (v + 1) := by
  rw [H, mul_comm 2, Int.ediv_mul_cancel (Int.two_dvd_mul_add_one v)]

theorem H_nonneg (v : ℤ) : 0 ≤ H v := by
  by_cases h : 0 ≤ v
  · have mul := mul_nonneg h (show 0 ≤ v + 1 by omega)
    linarith only [twice_H v, mul]
  · have mul := mul_nonneg (show 0 ≤ -v by omega) (show 0 ≤ -v - 1 by omega)
    linarith only [twice_H v, mul]

theorem triangular_displacement (t u : ℤ) : H (t + u) - H t = u * t + H u := by
  linarith only [twice_H (t + u), twice_H t, twice_H u]

theorem total_displacement (t u : ℤ) (t0 : 0 ≤ t) (tu0 : 0 ≤ t + u) :
    Progress.total (t + u) - Progress.total t = u * t + H u := by
  have base := Progress.twice_total t.toNat
  have next := Progress.twice_total (t + u).toNat
  rw [Int.toNat_of_nonneg t0] at base
  rw [Int.toNat_of_nonneg tu0] at next
  linarith only [base, next, twice_H u]

private theorem centered_max (Y rho a b U D Ut Dp : ℤ)
    (U0 : 0 ≤ U) (Ule : U ≤ Ut) (D0 : 0 ≤ D) (Dle : D ≤ Dp) :
    |(Y + rho + a + D) - (Y + b + U) - rho| ≤ |a - b| + max Dp Ut := by
  have rem : |D - U| ≤ max Dp Ut := abs_sub_le_of_nonneg_of_le
    D0 (Dle.trans (le_max_left _ _)) U0 (Ule.trans (le_max_right _ _))
  rw [show Y + rho + a + D - (Y + b + U) - rho = (a - b) + (D - U) by ring]
  exact (abs_add_le _ _).trans (add_le_add le_rfl rem)

/-- The same signed offsets work for both signs of `j` under the stated remainder bounds. -/
theorem bilateral_max {Y rho t B p j k m n D V W : ℤ}
    (D0 : 0 ≤ D) (Dle : D ≤ |j * k| * W) (V0 : 0 ≤ V) (Vle : V ≤ 2 * H (j * n)) :
    |(Y + rho + j * k * p + D) - (Y + j * m * t + H (j * m)) - rho| ≤
        |j| * |k * p - m * t| + max (|j * k| * W) (H (j * m)) ∧
    |(Y + rho + j * k * p + D) - (Y + j * n * B + V) - rho| ≤
        |j| * |k * p - n * B| + max (|j * k| * W) (2 * H (j * n)) := by
  have left := centered_max Y rho (j * k * p) (j * m * t) (H (j * m)) D (H (j * m))
    (|j * k| * W) (H_nonneg _) le_rfl D0 Dle
  have right := centered_max Y rho (j * k * p) (j * n * B) V D (2 * H (j * n))
    (|j * k| * W) V0 Vle D0 Dle
  rw [show j * k * p - j * m * t = j * (k * p - m * t) by ring, abs_mul] at left
  rw [show j * k * p - j * n * B = j * (k * p - n * B) by ring, abs_mul] at right
  exact ⟨left, right⟩

private theorem scale_bound {e j a M Q b : ℤ} (h : e ≤ |j| * a + M)
    (approximation : a * Q ≤ b) (hQ : 0 ≤ Q) : e * Q ≤ |j| * b + Q * M := by
  calc
    _ ≤ (|j| * a + M) * Q := mul_le_mul_of_nonneg_right h hQ
    _ = |j| * (a * Q) + Q * M := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left approximation (abs_nonneg j)) le_rfl

/-- Effective simultaneous choice, with the Diophantine errors bounded after scaling by `Q`. -/
theorem effective_bilateral_returns {t B p Q : ℕ} (ht : 0 < t) (hB : 0 < B) (hQ : 0 < Q) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ Q ^ 2 ∧ ∃ m n : ℤ,
      ∀ Y rho j D V W : ℤ, 0 ≤ D → D ≤ |j * (k : ℤ)| * W → 0 ≤ V → V ≤ 2 * H (j * n) →
        |(Y + rho + j * (k : ℤ) * p + D) - (Y + j * m * t + H (j * m)) - rho| * (Q : ℤ) ≤
          |j| * t + (Q : ℤ) * max (|j * (k : ℤ)| * W) (H (j * m)) ∧
        |(Y + rho + j * (k : ℤ) * p + D) - (Y + j * n * B + V) - rho| * (Q : ℤ) ≤
          |j| * B + (Q : ℤ) * max (|j * (k : ℤ)| * W) (2 * H (j * n)) := by
  obtain ⟨k, hk, cap, m, n, hm, hn⟩ := DirichletReturn.simultaneous_dirichlet (p := p) ht hB hQ
  refine ⟨k, hk, cap, m, n, ?_⟩
  intro Y rho j D V W D0 Dle V0 Vle
  obtain ⟨left, right⟩ := bilateral_max (Y := Y) (rho := rho) (t := t) (B := B) (p := p)
    (m := m) D0 Dle V0 Vle
  exact ⟨scale_bound left hm (Int.natCast_nonneg Q), scale_bound right hn (Int.natCast_nonneg Q)⟩

private theorem abs_sub_triangle (a b : ℤ) : |a - b| ≤ |a| + |b| := by
  simpa only [sub_eq_add_neg, abs_neg] using abs_add_le a (-b)

theorem residue_identity {Y Z T C p t B r u v U V D : ℤ}
    (hZ : Z = Y + r * p + D) (hT : T = Y + u * t + U) (hC : C = Y + v * B + V) :
    r * p * (B - t) - (u - v) * t * B =
      (B * (Z - T) - t * (Z - C)) + (B * U - t * V) - D * (B - t) := by
  rw [hZ, hT, hC]
  ring

/-- Necessary integer residue inequality for any two proposed prefix values `T` and `C`. -/
theorem residue_test_max {Y Z T C p t B r u v U V D Ut Vc Dp eT eC : ℤ}
    (t0 : 0 ≤ t) (tB : t ≤ B)
    (hZ : Z = Y + r * p + D) (hT : T = Y + u * t + U) (hC : C = Y + v * B + V)
    (U0 : 0 ≤ U) (Ule : U ≤ Ut) (V0 : 0 ≤ V) (Vle : V ≤ Vc) (D0 : 0 ≤ D) (Dle : D ≤ Dp)
    (hET : |Z - T| ≤ eT) (hEC : |Z - C| ≤ eC) :
    |r * p * (B - t) - (u - v) * t * B| ≤
      B * eT + t * eC + max (B * Ut) (t * Vc) + Dp * (B - t) := by
  have B0 := t0.trans tB
  have gap0 := sub_nonneg.mpr tB
  have errors : |B * (Z - T) - t * (Z - C)| ≤ B * eT + t * eC := by
    calc
      _ ≤ |B * (Z - T)| + |t * (Z - C)| := abs_sub_triangle _ _
      _ ≤ _ := by
        rw [abs_mul, abs_mul, abs_of_nonneg B0, abs_of_nonneg t0]
        exact add_le_add (mul_le_mul_of_nonneg_left hET B0) (mul_le_mul_of_nonneg_left hEC t0)
  have curvature : |B * U - t * V| ≤ max (B * Ut) (t * Vc) :=
    abs_sub_le_of_nonneg_of_le
      (mul_nonneg B0 U0) ((mul_le_mul_of_nonneg_left Ule B0).trans (le_max_left _ _))
      (mul_nonneg t0 V0) ((mul_le_mul_of_nonneg_left Vle t0).trans (le_max_right _ _))
  have prime : |D * (B - t)| ≤ Dp * (B - t) := by
    rw [abs_of_nonneg (mul_nonneg D0 gap0)]
    exact mul_le_mul_of_nonneg_right Dle gap0
  rw [residue_identity hZ hT hC]
  calc
    _ ≤ |(B * (Z - T) - t * (Z - C)) + (B * U - t * V)| + |D * (B - t)| :=
      abs_sub_triangle _ _
    _ ≤ _ := add_le_add ((abs_add_le _ _).trans (add_le_add errors curvature)) prime

theorem residue_test {Y Z T C p t B r u v U V D Ut Vc Dp eT eC : ℤ}
    (t0 : 0 ≤ t) (tB : t ≤ B)
    (hZ : Z = Y + r * p + D) (hT : T = Y + u * t + U) (hC : C = Y + v * B + V)
    (U0 : 0 ≤ U) (Ule : U ≤ Ut) (V0 : 0 ≤ V) (Vle : V ≤ Vc) (D0 : 0 ≤ D) (Dle : D ≤ Dp)
    (hET : |Z - T| ≤ eT) (hEC : |Z - C| ≤ eC) :
    |r * p * (B - t) - (u - v) * t * B| ≤
      B * eT + t * eC + (B * Ut + t * Vc) + Dp * (B - t) := by
  have Ut0 := mul_nonneg (t0.trans tB) (U0.trans Ule)
  have Vc0 := mul_nonneg t0 (V0.trans Vle)
  have both : max (B * Ut) (t * Vc) ≤ B * Ut + t * Vc := max_le (by omega) (by omega)
  exact (residue_test_max t0 tB hZ hT hC U0 Ule V0 Vle D0 Dle hET hEC).trans (by omega)

/-- Distances of consecutive terms from a center, with `a` the current distance. -/
def distances (a : ℕ) : List ℕ → List ℕ
  | [] => []
  | gap :: tail => (a + gap) :: distances (a + gap) tail

/-- The forward sum uses all visited terms. The backward sum removes the center and all
    visited terms except the far endpoint, so the farthest gap is omitted. -/
def forwardCurvature (gaps : List ℕ) : ℤ := (distances 0 gaps).sum

def backwardCurvature (gaps : List ℕ) : ℤ := forwardCurvature gaps.dropLast

private theorem sum_affine_distances (B c : ℤ) (a : ℕ) (gaps : List ℕ) :
    ((distances a gaps).map (fun d : ℕ => B + c * (d : ℤ))).sum =
      (gaps.length : ℤ) * B + c * ((distances a gaps).sum : ℤ) := by
  induction gaps generalizing a with
  | nil => simp [distances]
  | cons g tail ih =>
    simp only [distances, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ, Nat.cast_add]
    rw [ih]
    ring

theorem forward_displacement (B : ℤ) (gaps : List ℕ) :
    ((distances 0 gaps).map (fun d : ℕ => B + (d : ℤ))).sum =
      (gaps.length : ℤ) * B + forwardCurvature gaps := by
  simpa only [one_mul, forwardCurvature] using sum_affine_distances B 1 0 gaps

theorem backward_displacement (B : ℤ) (gaps : List ℕ) (nonempty : gaps ≠ []) :
    -((B :: (distances 0 gaps.dropLast).map (fun d : ℕ => B - (d : ℤ))).sum) =
      -(gaps.length : ℤ) * B + backwardCurvature gaps := by
  cases gaps with
  | nil => exact (nonempty rfl).elim
  | cons g tail =>
    have sum := sum_affine_distances B (-1) 0 (g :: tail).dropLast
    simp only [neg_one_mul, ← sub_eq_add_neg, List.length_dropLast_cons] at sum
    rw [List.sum_cons, sum]
    simp only [backwardCurvature, forwardCurvature, List.length_cons, Nat.cast_succ]
    ring

private theorem H_succ (v : ℤ) : H (v + 1) = H v + v + 1 := by
  linarith only [twice_H (v + 1), twice_H v]

private theorem H_reflection (v : ℤ) : H (-v - 1) = H v := by
  linarith only [twice_H (-v - 1), twice_H v]

private theorem distances_sum_bounds (gaps : List ℕ) (a : ℕ)
    (gaps_ok : ∀ g ∈ gaps, 1 ≤ g ∧ g ≤ 2) :
    (a : ℤ) * gaps.length + H gaps.length ≤ (distances a gaps).sum ∧
    ((distances a gaps).sum : ℤ) ≤ (a : ℤ) * gaps.length + 2 * H gaps.length := by
  induction gaps generalizing a with
  | nil => simp [distances, H]
  | cons g tail ih =>
    obtain ⟨lo, hi⟩ := ih (a + g) (fun h hh => gaps_ok h (List.mem_cons_of_mem g hh))
    obtain ⟨glo, ghi⟩ := gaps_ok g (List.mem_cons_self ..)
    have mult0 : (0 : ℤ) ≤ (tail.length : ℤ) + 1 := by positivity
    have addlo := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ g by exact_mod_cast glo) mult0
    have addhi := mul_le_mul_of_nonneg_right (show (g : ℤ) ≤ 2 by exact_mod_cast ghi) mult0
    simp only [Nat.cast_add] at lo hi
    simp only [distances, List.sum_cons, List.length_cons, Nat.cast_succ, Nat.cast_add, H_succ]
    exact ⟨by linarith only [lo, addlo], by linarith only [hi, addhi]⟩

theorem forward_curvature_bounds (gaps : List ℕ) (gaps_ok : ∀ g ∈ gaps, 1 ≤ g ∧ g ≤ 2) :
    H (gaps.length : ℤ) ≤ forwardCurvature gaps ∧ forwardCurvature gaps ≤ 2 * H (gaps.length : ℤ) := by
  simpa [forwardCurvature] using distances_sum_bounds gaps 0 gaps_ok

theorem backward_curvature_bounds (gaps : List ℕ) (gaps_ok : ∀ g ∈ gaps, 1 ≤ g ∧ g ≤ 2) :
    H (-(gaps.length : ℤ)) ≤ backwardCurvature gaps ∧
    backwardCurvature gaps ≤ 2 * H (-(gaps.length : ℤ)) := by
  cases gaps with
  | nil => simp [backwardCurvature, forwardCurvature, distances, H]
  | cons g tail =>
    have eq : H (-((g :: tail).length : ℤ)) = H ((g :: tail).dropLast.length : ℤ) := by
      simp only [List.length_cons, Nat.cast_succ, List.length_dropLast_cons]
      rw [show -(↑tail.length + 1 : ℤ) = -(↑tail.length : ℤ) - 1 by ring, H_reflection]
    rw [eq]
    exact forward_curvature_bounds (g :: tail).dropLast (fun h hh => gaps_ok h (List.mem_of_mem_dropLast hh))

/-- Successive nonprime cuts at or above 4 have gaps of one or two. -/
theorem consecutive_nonprime_gap {a b : ℕ} (ha : 4 ≤ a) (hab : a < b)
    (between : ∀ c : ℕ, a < c → c < b → c.Prime) : 1 ≤ b - a ∧ b - a ≤ 2 := by
  refine ⟨by omega, ?_⟩
  by_contra! long
  have p1 := ((between (a + 1) (by omega) (by omega)).eq_two_or_odd).resolve_left (by omega)
  have p2 := ((between (a + 2) (by omega) (by omega)).eq_two_or_odd).resolve_left (by omega)
  omega

#print axioms twice_H
#print axioms H_nonneg
#print axioms triangular_displacement
#print axioms total_displacement
#print axioms bilateral_max
#print axioms effective_bilateral_returns
#print axioms residue_identity
#print axioms residue_test_max
#print axioms residue_test
#print axioms forward_displacement
#print axioms backward_displacement
#print axioms forward_curvature_bounds
#print axioms backward_curvature_bounds
#print axioms consecutive_nonprime_gap

end OMA.S_mo_212985.BilateralReturn
