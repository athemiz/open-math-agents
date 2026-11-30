import Mathlib.Tactic
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.RingTheory.Int.Basic

namespace MO212985.NormGap

def norm43 (a b : ℤ) : ℤ :=
  a ^ 2 + 43 * a * b + b ^ 2

private theorem norm_neg (a b : ℤ) : norm43 (-a) (-b) = norm43 a b := by
  unfold norm43
  ring

private theorem norm_opposite_swap (a b : ℤ) : norm43 b (-a) = norm43 a (-b) := by
  unfold norm43
  ring

private theorem reduce_opposite (M : ℕ) :
    ∀ x y : ℤ, x.toNat = M → 0 < x → x ≤ y → 0 < norm43 x (-y) →
      ∃ a b : ℤ, 0 ≤ a ∧ 0 ≤ b ∧ norm43 a b = norm43 x (-y) := by
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro x y hxM hx hxy hNorm
    have hLarge : 42 * x < y := by
      by_contra! hSmall
      have hProd := mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hSmall)
      unfold norm43 at hNorm
      nlinarith only [hProd, hNorm, sq_nonneg x]
    let z := 43 * x - y
    have hzx : z < x := by dsimp [z]; omega
    have hVieta : norm43 x (-z) = norm43 x (-y) := by
      dsimp [z, norm43]
      ring
    by_cases hz : 0 < z
    · have hDecrease : z.toNat < M := by omega
      have hSwap := norm_opposite_swap x z
      obtain ⟨a, b, ha, hb, hab⟩ :=
        ih z.toNat hDecrease z x rfl hz hzx.le (by rw [hSwap, hVieta]; exact hNorm)
      exact ⟨a, b, ha, hb, hab.trans (hSwap.trans hVieta)⟩
    · exact ⟨x, -z, hx.le, by omega, hVieta⟩

private theorem reduce_with_first_nonnegative {a b : ℤ}
    (ha : 0 ≤ a) (hNorm : 0 < norm43 a b) :
    ∃ x y : ℤ, 0 ≤ x ∧ 0 ≤ y ∧ norm43 x y = norm43 a b := by
  by_cases hb : 0 ≤ b
  · exact ⟨a, b, ha, hb, rfl⟩
  by_cases ha0 : a = 0
  · subst a
    exact ⟨0, -b, le_rfl, by omega, by unfold norm43; ring⟩
  by_cases hab : a ≤ -b
  · obtain ⟨x, y, hx, hy, heq⟩ :=
      reduce_opposite a.toNat a (-b) rfl (by omega) hab (by simpa only [neg_neg] using hNorm)
    exact ⟨x, y, hx, hy, by simpa only [neg_neg] using heq⟩
  · have hSwap : norm43 (-b) (-a) = norm43 a b := by
      simpa only [neg_neg] using norm_opposite_swap a (-b)
    obtain ⟨x, y, hx, hy, heq⟩ :=
      reduce_opposite (-b).toNat (-b) a rfl (by omega) (by omega) (by rwa [hSwap])
    exact ⟨x, y, hx, hy, heq.trans hSwap⟩

/-- A positive norm admits a representative with two nonnegative coordinates. -/
theorem nonnegative_reduction {a b : ℤ} (hNorm : 0 < norm43 a b) :
    ∃ x y : ℤ, 0 ≤ x ∧ 0 ≤ y ∧ norm43 x y = norm43 a b := by
  by_cases ha : 0 ≤ a
  · exact reduce_with_first_nonnegative ha hNorm
  · obtain ⟨x, y, hx, hy, hEq⟩ := reduce_with_first_nonnegative (a := -a) (b := -b)
        (by omega) (by rwa [norm_neg])
    exact ⟨x, y, hx, hy, hEq.trans (norm_neg a b)⟩

/-- A positive norm below 45 is a square. -/
theorem small_norm_is_square {a b : ℤ}
    (hPos : 0 < norm43 a b) (hSmall : norm43 a b < 45) :
    ∃ c : ℤ, 0 ≤ c ∧ norm43 a b = c ^ 2 := by
  obtain ⟨x, y, hx, hy, heq⟩ := nonnegative_reduction hPos
  by_cases hx0 : x = 0
  · subst x
    exact ⟨y, hy, by rw [← heq]; simp [norm43]⟩
  by_cases hy0 : y = 0
  · subst y
    exact ⟨x, hx, by rw [← heq]; simp [norm43]⟩
  have hx1 : 1 ≤ x := by omega
  have hy1 : 1 ≤ y := by omega
  have hxy := mul_le_mul hx1 hy1 (by norm_num : (0 : ℤ) ≤ 1) hx
  have hx2 := mul_le_mul hx1 hx1 (by norm_num : (0 : ℤ) ≤ 1) hx
  have hy2 := mul_le_mul hy1 hy1 (by norm_num : (0 : ℤ) ≤ 1) hy
  unfold norm43 at heq hSmall
  nlinarith only [hSmall, heq, hxy, hx2, hy2]

theorem no_norm_31 (a b : ℤ) : norm43 a b ≠ 31 := by
  intro h
  obtain ⟨c, hc, hc2⟩ := small_norm_is_square (a := a) (b := b)
    (by omega) (by omega)
  by_cases hc5 : c ≤ 5
  · have hBound := mul_le_mul hc5 hc5 hc (by norm_num : (0 : ℤ) ≤ 5)
    nlinarith only [h, hc2, hBound]
  · have hc6 : 6 ≤ c := by omega
    have hBound := mul_le_mul hc6 hc6 (by norm_num : (0 : ℤ) ≤ 6) hc
    nlinarith only [h, hc2, hBound]

theorem prime_727163149 : Nat.Prime 727163149 := by
  apply lucas_primality 727163149 2
  · reduce_mod_char
  · intro q hq hd
    change q ∣ 2 * 2 * 3 * 1259 * 48131 at hd
    simp only [hq.dvd_mul, or_self] at hd
    rcases hd with ((hd | hd) | hd) | hd
    · have hq2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd
      subst q
      reduce_mod_char
      decide
    · have hq3 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hd
      subst q
      reduce_mod_char
      decide
    · have hq1259 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1259)).mp hd
      subst q
      reduce_mod_char
      decide
    · have hq48131 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 48131)).mp hd
      subst q
      reduce_mod_char
      decide

private theorem cancel_large_norm {A B a b : ℤ}
    (hA : ¬ (727163149 : ℤ) ∣ A) (hAB : norm43 A B = 31 * 727163149)
    (ha : norm43 a b = 727163149) (hDiv : (727163149 : ℤ) ∣ A * a - B * b) :
    False := by
  let x := A * a - B * b
  let y := B * a + (A + 43 * B) * b
  have hScaled : A * y = B * x + 727163149 * (31 * b) := by
    dsimp [x, y]
    unfold norm43 at hAB
    linear_combination b * hAB
  have hProductDiv : (727163149 : ℤ) ∣ A * y := by
    rw [hScaled]
    exact dvd_add (dvd_mul_of_dvd_right hDiv B) (dvd_mul_right _ _)
  have hY := (Int.Prime.dvd_mul' prime_727163149 hProductDiv).resolve_left hA
  have hNormMul : norm43 x y = norm43 A B * norm43 a b := by
    dsimp [x, y, norm43]
    ring
  rw [hAB, ha] at hNormMul
  obtain ⟨u, hu⟩ := hDiv
  obtain ⟨v, hv⟩ := hY
  change x = 727163149 * u at hu
  change y = 727163149 * v at hv
  rw [hu, hv] at hNormMul
  have hCancel : (727163149 : ℤ) ^ 2 * norm43 u v = 727163149 ^ 2 * 31 := calc
    _ = norm43 (727163149 * u) (727163149 * v) := by unfold norm43; ring
    _ = 31 * 727163149 * 727163149 := hNormMul
    _ = _ := by ring
  exact no_norm_31 u v (mul_left_cancel₀ (by norm_num) hCancel)

/-- The norm of the fixed element with coordinates (8615, 53053) is 31 times
the prime. One of the two conjugate products would give norm 31 after division. -/
theorem no_norm_727163149 (a b : ℤ) : norm43 a b ≠ 727163149 := by
  intro h
  let A : ℤ := 8615
  let B : ℤ := 53053
  have hAB : norm43 A B = 31 * 727163149 := by norm_num [A, B, norm43]
  have hDiv : (727163149 : ℤ) ∣ (A * a - B * b) * (B * a - A * b) := by
    refine ⟨A * B - 31 * a * b, ?_⟩
    unfold norm43 at h hAB
    linear_combination A * B * h - a * b * hAB
  rcases Int.Prime.dvd_mul' prime_727163149 hDiv with hFirst | hSecond
  · exact cancel_large_norm (by decide : ¬ (727163149 : ℤ) ∣ A) hAB h hFirst
  · have hBA : norm43 B A = 31 * 727163149 := by norm_num [A, B, norm43]
    exact cancel_large_norm (by decide : ¬ (727163149 : ℤ) ∣ B) hBA h hSecond

end MO212985.NormGap
