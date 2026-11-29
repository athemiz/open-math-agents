import Mathlib

namespace OMA.S_mo_212985.DirichletReturn

private def cell (u p Q x : ℕ) : ℕ := Q * (x * p % u) / u

private theorem cell_lt {u p Q x : ℕ} (hu : 0 < u) (hQ : 0 < Q) : cell u p Q x < Q :=
  (Nat.div_lt_iff_lt_mul hu).mpr (Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ hu) hQ)

private theorem scaled_remainders_close {a b u Q : ℕ} (hu : 0 < u)
    (same : Q * a / u = Q * b / u) : |(a : ℤ) - b| * (Q : ℤ) < u := by
  have decompA : (((Q * a) % u : ℕ) : ℤ) + (u : ℤ) * ((Q * a / u : ℕ) : ℤ) =
      (Q : ℤ) * a := by exact_mod_cast Nat.mod_add_div (Q * a) u
  have decompB : (((Q * b) % u : ℕ) : ℤ) + (u : ℤ) * ((Q * b / u : ℕ) : ℤ) =
      (Q : ℤ) * b := by exact_mod_cast Nat.mod_add_div (Q * b) u
  have lowA : (((Q * a) % u : ℕ) : ℤ) < u := by exact_mod_cast Nat.mod_lt (Q * a) hu
  have lowB : (((Q * b) % u : ℕ) : ℤ) < u := by exact_mod_cast Nat.mod_lt (Q * b) hu
  have diff : ((a : ℤ) - b) * Q = (((Q * a) % u : ℕ) : ℤ) - (((Q * b) % u : ℕ) : ℤ) := by
    rw [same] at decompA
    calc
      _ = (Q : ℤ) * a - (Q : ℤ) * b := by ring
      _ = _ := by rw [← decompA, ← decompB]; ring
  calc
    _ = |((a : ℤ) - b) * (Q : ℤ)| := by rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg Q)]
    _ < u := by rw [diff, abs_lt]; omega

private theorem approximation_of_same_cell {x y u p Q : ℕ} (hu : 0 < u) (xy : x < y)
    (same : cell u p Q y = cell u p Q x) :
    ∃ m : ℤ, |((y - x : ℕ) : ℤ) * p - m * u| * (Q : ℤ) < u := by
  let m : ℤ := ((y * p / u : ℕ) : ℤ) - ((x * p / u : ℕ) : ℤ)
  refine ⟨m, ?_⟩
  have dx : ((x * p % u : ℕ) : ℤ) + (u : ℤ) * ((x * p / u : ℕ) : ℤ) =
      (x : ℤ) * p := by exact_mod_cast Nat.mod_add_div (x * p) u
  have dy : ((y * p % u : ℕ) : ℤ) + (u : ℤ) * ((y * p / u : ℕ) : ℤ) =
      (y : ℤ) * p := by exact_mod_cast Nat.mod_add_div (y * p) u
  have diff : ((y - x : ℕ) : ℤ) * p - m * u =
      ((y * p % u : ℕ) : ℤ) - ((x * p % u : ℕ) : ℤ) := by
    rw [Nat.cast_sub xy.le]
    change ((y : ℤ) - x) * p - (((y * p / u : ℕ) : ℤ) - ((x * p / u : ℕ) : ℤ)) * u =
      ((y * p % u : ℕ) : ℤ) - ((x * p % u : ℕ) : ℤ)
    linear_combination dx - dy
  rw [diff]
  exact scaled_remainders_close hu same

/-- Two simultaneous integer-multiple approximations from `Q² + 1` points in `Q²` boxes. -/
theorem simultaneous_dirichlet_strict {t B p Q : ℕ} (ht : 0 < t) (hB : 0 < B) (hQ : 0 < Q) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ Q ^ 2 ∧ ∃ m n : ℤ,
      |(k : ℤ) * p - m * t| * (Q : ℤ) < t ∧ |(k : ℤ) * p - n * B| * (Q : ℤ) < B := by
  let boxes := (Finset.range Q).product (Finset.range Q)
  let points := Finset.range (Q ^ 2 + 1)
  let toBox := fun x => (cell t p Q x, cell B p Q x)
  have card : boxes.card < points.card := by simp [boxes, points, pow_two]
  have within : Set.MapsTo toBox points boxes := by
    intro x _
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (cell_lt ht hQ),
      Finset.mem_range.mpr (cell_lt hB hQ)⟩
  obtain ⟨x, y, xy, hy, heq⟩ : ∃ x y : ℕ, x < y ∧ y < Q ^ 2 + 1 ∧ toBox y = toBox x := by
    obtain ⟨x, hx, y, hy, ne, eq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to card within
    rcases lt_or_gt_of_ne ne with order | order
    · exact ⟨x, y, order, Finset.mem_range.mp hy, eq.symm⟩
    · exact ⟨y, x, order, Finset.mem_range.mp hx, eq⟩
  obtain ⟨m, hm⟩ := approximation_of_same_cell ht xy (congrArg Prod.fst heq)
  obtain ⟨n, hn⟩ := approximation_of_same_cell hB xy (congrArg Prod.snd heq)
  exact ⟨y - x, by omega, by omega, m, n, hm, hn⟩

theorem simultaneous_dirichlet {t B p Q : ℕ} (ht : 0 < t) (hB : 0 < B) (hQ : 0 < Q) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ Q ^ 2 ∧ ∃ m n : ℤ,
      |(k : ℤ) * p - m * t| * (Q : ℤ) ≤ t ∧ |(k : ℤ) * p - n * B| * (Q : ℤ) ≤ B := by
  obtain ⟨k, hk, bound, m, n, hm, hn⟩ := simultaneous_dirichlet_strict (p := p) ht hB hQ
  exact ⟨k, hk, bound, m, n, hm.le, hn.le⟩

/-- The approximation to the difference of the two slopes, with denominators cleared. -/
theorem scaled_drift_error {t B p Q k : ℕ} {m n : ℤ}
    (hm : |(k : ℤ) * p - m * t| * (Q : ℤ) ≤ t)
    (hn : |(k : ℤ) * p - n * B| * (Q : ℤ) ≤ B) :
    |(m - n) * t * B - (k : ℤ) * p * ((B : ℤ) - t)| * (Q : ℤ) ≤ 2 * (t : ℤ) * B := by
  let e₁ := (k : ℤ) * p - m * t
  let e₂ := (k : ℤ) * p - n * B
  have h₁ : |e₁| * (Q : ℤ) ≤ t := hm
  have h₂ : |e₂| * (Q : ℤ) ≤ B := hn
  have eq : (m - n) * t * B - (k : ℤ) * p * ((B : ℤ) - t) = e₂ * t - e₁ * B := by
    dsimp [e₁, e₂]
    ring
  rw [eq]
  calc
    _ ≤ (|e₂ * t| + |e₁ * B|) * (Q : ℤ) := by
      apply mul_le_mul_of_nonneg_right _ (Int.natCast_nonneg Q)
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (e₂ * (t : ℤ)) (-(e₁ * (B : ℤ)))
    _ = (|e₂| * Q) * t + (|e₁| * Q) * B := by
      rw [abs_mul, abs_mul, abs_of_nonneg (Int.natCast_nonneg t), abs_of_nonneg (Int.natCast_nonneg B)]
      ring
    _ ≤ _ := (add_le_add (mul_le_mul_of_nonneg_right h₂ (Int.natCast_nonneg t))
      (mul_le_mul_of_nonneg_right h₁ (Int.natCast_nonneg B))).trans_eq (by ring)

/-- Beyond the indicated scaled threshold, any pair of approximants has difference above `D`. -/
theorem drift_exceeds {t B p Q k : ℕ} {m n D : ℤ}
    (hm : |(k : ℤ) * p - m * t| * (Q : ℤ) ≤ t)
    (hn : |(k : ℤ) * p - n * B| * (Q : ℤ) ≤ B)
    (large : D * t * B * Q + 2 * (t : ℤ) * B < (k : ℤ) * p * ((B : ℤ) - t) * Q) :
    D < m - n := by
  have scaled : |((m - n) * t * B - (k : ℤ) * p * ((B : ℤ) - t)) * (Q : ℤ)| ≤
      2 * (t : ℤ) * B := by
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg Q)]
    exact scaled_drift_error hm hn
  have low := (abs_le.mp scaled).1
  by_contra! small
  have upper := mul_le_mul_of_nonneg_right small (show 0 ≤ (t : ℤ) * B * Q by positivity)
  linarith only [large, low, upper]

/-- A multiple of both denominators gives exact returns at arbitrarily large indices and drift. -/
theorem unbounded_exact_returns {t B p : ℕ} (ht : 0 < t) (h : t < B) (hp : 0 < p)
    (K D : ℕ) : ∃ k : ℕ, K < k ∧ ∃ m n : ℤ, (D : ℤ) < m - n ∧
      (k : ℤ) * p = m * t ∧ (k : ℤ) * p = n * B := by
  let c := max K D + 1
  refine ⟨c * t * B, ?_, (c : ℤ) * B * p, (c : ℤ) * t * p, ?_, ?_, ?_⟩
  · have hc : K < c := Nat.lt_succ_of_le (le_max_left K D)
    have hB : 0 < B := lt_trans ht h
    have hprod : 1 ≤ t * B := Nat.succ_le_iff.mpr (Nat.mul_pos ht hB)
    calc
      K < c := hc
      _ ≤ c * (t * B) := by simpa only [mul_one] using Nat.mul_le_mul_left c hprod
      _ = c * t * B := (Nat.mul_assoc c t B).symm
  · have hc : D < c := Nat.lt_succ_of_le (le_max_right K D)
    have hcZ : (D : ℤ) < c := by exact_mod_cast hc
    have hpZ : (1 : ℤ) ≤ p := by omega
    have drift : (1 : ℤ) ≤ (B : ℤ) - t := by omega
    have one : (1 : ℤ) ≤ ((B : ℤ) - t) * p := one_le_mul_of_one_le_of_one_le drift hpZ
    calc
      (D : ℤ) < c := hcZ
      _ ≤ (c : ℤ) * (((B : ℤ) - t) * p) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left one (Int.natCast_nonneg c)
      _ = (c : ℤ) * B * p - (c : ℤ) * t * p := by ring
  · push_cast
    ring
  · push_cast
    ring

#print axioms simultaneous_dirichlet_strict
#print axioms simultaneous_dirichlet
#print axioms scaled_drift_error
#print axioms drift_exceeds
#print axioms unbounded_exact_returns

end OMA.S_mo_212985.DirichletReturn
