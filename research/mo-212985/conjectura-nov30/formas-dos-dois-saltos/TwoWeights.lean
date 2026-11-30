import Mathlib.Tactic

namespace MO212985.TwoWeights

/-- Factoring the difference of squares leaves the equal or opposite roots.
    The opposite roots in this positive interval would sum to the odd modulus. -/
private theorem eq_of_dvd_sq_sub {s x y : ℤ}
    (hs : Prime s) (hso : Odd s) (hxo : Odd x) (hyo : Odd y)
    (hx : 0 < x ∧ x < s) (hy : 0 < y ∧ y < s)
    (h : s ∣ x ^ 2 - y ^ 2) : x = y := by
  rw [show x ^ 2 - y ^ 2 = (x - y) * (x + y) by ring] at h
  rcases hs.dvd_mul.mp h with hdiff | hsum
  · by_cases horder : y ≤ x
    · have hz := Int.eq_zero_of_dvd_of_nonneg_of_lt
        (show 0 ≤ x - y by omega) (show x - y < s by omega) hdiff
      omega
    · have hflip : s ∣ y - x := by
        simpa only [neg_sub] using (dvd_neg.mpr hdiff : s ∣ -(x - y))
      have hz := Int.eq_zero_of_dvd_of_nonneg_of_lt
        (show 0 ≤ y - x by omega) (show y - x < s by omega) hflip
      omega
  · obtain ⟨k, hk⟩ := hsum
    have hs₀ : 0 ≤ s := by omega
    have hk₀ : 0 < k := by
      by_contra! hnonpos
      have := mul_nonpos_of_nonneg_of_nonpos hs₀ hnonpos
      omega
    have hk₂ : k < 2 := by
      by_contra! hbig
      have := mul_le_mul_of_nonneg_left hbig hs₀
      omega
    have hk₁ : k = 1 := by omega
    rw [hk₁, mul_one] at hk
    obtain ⟨i, hi⟩ := hso
    obtain ⟨j, hj⟩ := hxo
    obtain ⟨l, hl⟩ := hyo
    omega

/-- A weight invertible modulo a prime can be cancelled in the first coordinate. -/
private theorem dvd_first_sq_sub {p Q A D a b : ℤ}
    (hp : Prime p) (hQ : ¬ p ∣ Q)
    (h : Q * A + p * D = Q * a ^ 2 + p * b ^ 2) :
    p ∣ A - a ^ 2 := by
  have hprod : p ∣ Q * (A - a ^ 2) := ⟨b ^ 2 - D, by linear_combination h⟩
  exact (hp.dvd_mul.mp hprod).resolve_left hQ

/-- The two weights determine both square coordinates and both coefficients.
    Nondivisibility expresses invertibility modulo the prime p. -/
theorem two_weights {p r : ℕ} {q A D a₁ a₂ b₁ b₂ : ℤ}
    (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r)
    (hpo : Odd p) (hro : Odd r)
    (hq : ¬ (p : ℤ) ∣ q) (hqr : ¬ (p : ℤ) ∣ q + (r : ℤ))
    (ha₁ : Odd a₁) (ha₂ : Odd a₂) (hb₁ : Odd b₁) (hb₂ : Odd b₂)
    (ha₁range : 0 < a₁ ∧ a₁ < (p : ℤ)) (ha₂range : 0 < a₂ ∧ a₂ < (p : ℤ))
    (hb₁range : 0 < b₁ ∧ b₁ < (r : ℤ)) (hb₂range : 0 < b₂ ∧ b₂ < (r : ℤ))
    (h₁ : q * A + (p : ℤ) * D = q * a₁ ^ 2 + (p : ℤ) * b₁ ^ 2)
    (h₂ : (q + (r : ℤ)) * A + (p : ℤ) * D =
      (q + (r : ℤ)) * a₂ ^ 2 + (p : ℤ) * b₂ ^ 2) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ A = a₁ ^ 2 ∧ D = b₁ ^ 2 := by
  have hpZ := Nat.prime_iff_prime_int.mp hp
  have hrZ := Nat.prime_iff_prime_int.mp hr
  have haDiv : (p : ℤ) ∣ a₁ ^ 2 - a₂ ^ 2 := by
    rw [show a₁ ^ 2 - a₂ ^ 2 = (A - a₂ ^ 2) - (A - a₁ ^ 2) by ring]
    exact dvd_sub (dvd_first_sq_sub hpZ hqr h₂) (dvd_first_sq_sub hpZ hq h₁)
  have ha : a₁ = a₂ :=
    eq_of_dvd_sq_sub hpZ hpo.natCast ha₁ ha₂ ha₁range ha₂range haDiv
  subst a₂
  have hrp : ¬ (r : ℤ) ∣ (p : ℤ) := by
    intro hdiv
    exact hpr ((Nat.prime_dvd_prime_iff_eq hr hp).mp (Int.natCast_dvd_natCast.mp hdiv)).symm
  have hbProd : (r : ℤ) ∣ (p : ℤ) * (b₂ ^ 2 - b₁ ^ 2) :=
    ⟨A - a₁ ^ 2, by linear_combination h₁ - h₂⟩
  have hbDiv := (hrZ.dvd_mul.mp hbProd).resolve_left hrp
  have hb : b₂ = b₁ :=
    eq_of_dvd_sq_sub hrZ hro.natCast hb₂ hb₁ hb₂range hb₁range hbDiv
  subst b₂
  have hAz : (r : ℤ) * (A - a₁ ^ 2) = 0 := by linear_combination h₂ - h₁
  have hr0 : (r : ℤ) ≠ 0 := by exact_mod_cast hr.ne_zero
  have hA : A = a₁ ^ 2 := sub_eq_zero.mp ((mul_eq_zero.mp hAz).resolve_left hr0)
  have hDz : (p : ℤ) * (D - b₁ ^ 2) = 0 := by
    linear_combination h₁ - q * hA
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  exact ⟨rfl, rfl, hA, sub_eq_zero.mp ((mul_eq_zero.mp hDz).resolve_left hp0)⟩

/-- Translating two distinct odd squares by the same positive multiple of eight
forces the translation to exceed a lower bound fixed by the original centers. -/
theorem separated_squares {x y E a b : ℤ} (hx : 0 < x) (hxy : x < y)
    (ha : 0 < a) (hb : 0 < b) (hE : 0 < E)
    (ox : Odd x) (oy : Odd y) (oa : Odd a) (ob : Odd b)
    (first : a ^ 2 = x ^ 2 + 8 * E) (second : b ^ 2 = y ^ 2 + 8 * E) :
    x * y < 2 * E * (y - x) := by
  have xa : x < a := by
    by_contra! h
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ x + a by omega), first, hE]
  have yb : y < b := by
    by_contra! h
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ y + b by omega), second, hE]
  obtain ⟨i, hi⟩ := ox
  obtain ⟨j, hj⟩ := oy
  obtain ⟨k, hk⟩ := oa
  obtain ⟨l, hl⟩ := ob
  let u := k - i
  let v := l - j
  have au : a = x + 2 * u := by dsimp [u]; omega
  have bv : b = y + 2 * v := by dsimp [v]; omega
  have hu : 0 < u := by omega
  have hv : 0 < v := by omega
  rw [au] at first
  rw [bv] at second
  have id : v * (y - x) = (u - v) * (x + u + v) := by nlinarith only [first, second]
  have delta : 0 < u - v := by
    apply pos_of_mul_pos_left (b := x + u + v)
    · rw [← id]
      exact mul_pos hv (sub_pos.mpr hxy)
    · omega
  have small : x < v * (y - x) := by
    rw [id]
    have more := mul_nonneg (show 0 ≤ u - v - 1 by omega) (show 0 ≤ x + u + v by omega)
    nlinarith only [more, hu, hv]
  have vy : v * y ≤ 2 * E := by nlinarith only [second, sq_nonneg v]
  have lower := mul_lt_mul_of_pos_right small (show 0 < y by omega)
  have upper := mul_le_mul_of_nonneg_right vy (sub_nonneg.mpr hxy.le)
  nlinarith only [lower, upper]

/-- The common height bound controls both coordinates of any representation. -/
private theorem weight_coordinate_bounds {p Q A D a b : ℤ}
    (hp : 0 < p) (hQ : p ≤ Q ∧ Q ≤ 4 * p) (hAD : A ≤ D) (hD₀ : 0 ≤ D)
    (hheight : 5 * D < p ^ 2)
    (h : Q * A + p * D = Q * a ^ 2 + p * b ^ 2) :
    a < p ∧ b < p := by
  have hN : Q * A + p * D < p * p ^ 2 := calc
    Q * A + p * D ≤ Q * D + p * D :=
      add_le_add (mul_le_mul_of_nonneg_left hAD (hp.le.trans hQ.1)) le_rfl
    _ = (Q + p) * D := by ring
    _ ≤ (5 * p) * D := mul_le_mul_of_nonneg_right (by omega) hD₀
    _ = p * (5 * D) := by ring
    _ < p * p ^ 2 := mul_lt_mul_of_pos_left hheight hp
  have hcoord (z : ℤ) (hz : p * z ^ 2 < p * p ^ 2) : z < p := by
    by_contra! hzp
    have hsquare : p ^ 2 ≤ z ^ 2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hzp) (show 0 ≤ z + p by omega)]
    exact (not_le_of_gt hz) (mul_le_mul_of_nonneg_left hsquare hp.le)
  constructor
  · apply hcoord
    calc
      p * a ^ 2 ≤ Q * a ^ 2 := mul_le_mul_of_nonneg_right hQ.1 (sq_nonneg a)
      _ ≤ Q * a ^ 2 + p * b ^ 2 := le_add_of_nonneg_right (mul_nonneg hp.le (sq_nonneg b))
      _ = Q * A + p * D := h.symm
      _ < p * p ^ 2 := hN
  · apply hcoord
    calc
      p * b ^ 2 ≤ Q * a ^ 2 + p * b ^ 2 :=
        le_add_of_nonneg_left (mul_nonneg (hp.le.trans hQ.1) (sq_nonneg a))
      _ = Q * A + p * D := h.symm
      _ < p * p ^ 2 := hN

/-- At a common translated height, independent odd positive representations at
the two weights are equivalent to vanishing excess. -/
theorem zero_excess_iff_two_weights {p r : ℕ} {q x y E A D : ℤ}
    (hp : p.Prime) (hr : r.Prime) (hpr : p < r) (hpo : Odd p) (hro : Odd r)
    (hq : ¬ (p : ℤ) ∣ q) (hqr : ¬ (p : ℤ) ∣ q + (r : ℤ))
    (hQ₁ : (p : ℤ) ≤ q ∧ q ≤ 4 * (p : ℤ))
    (hQ₂ : (p : ℤ) ≤ q + (r : ℤ) ∧ q + (r : ℤ) ≤ 4 * (p : ℤ))
    (hx : 0 < x) (hxy : x < y) (ox : Odd x) (oy : Odd y)
    (hE : 0 ≤ E ∧ E < (p : ℤ))
    (hA : A = x ^ 2 + 8 * E) (hD : D = y ^ 2 + 8 * E)
    (hheight : 5 * D < (p : ℤ) ^ 2) (hsep : 2 * (p : ℤ) * (y - x) ≤ x * y) :
    E = 0 ↔
      (∃ a b : ℤ, 0 < a ∧ 0 < b ∧ Odd a ∧ Odd b ∧
        q * A + (p : ℤ) * D = q * a ^ 2 + (p : ℤ) * b ^ 2) ∧
      (∃ a b : ℤ, 0 < a ∧ 0 < b ∧ Odd a ∧ Odd b ∧
        (q + (r : ℤ)) * A + (p : ℤ) * D =
          (q + (r : ℤ)) * a ^ 2 + (p : ℤ) * b ^ 2) := by
  have hy : 0 < y := hx.trans hxy
  constructor
  · intro he
    constructor
    · refine ⟨x, y, hx, hy, ox, oy, ?_⟩
      simp [hA, hD, he]
    · refine ⟨x, y, hx, hy, ox, oy, ?_⟩
      simp [hA, hD, he]
  · rintro ⟨⟨a₁, b₁, ha₁, hb₁, oa₁, ob₁, h₁⟩, ⟨a₂, b₂, ha₂, hb₂, oa₂, ob₂, h₂⟩⟩
    have hp₀ : 0 < (p : ℤ) := by exact_mod_cast hp.pos
    have hprZ : (p : ℤ) < (r : ℤ) := by exact_mod_cast hpr
    have hAD : A ≤ D := by
      nlinarith only [hA, hD, mul_nonneg (sub_nonneg.mpr hxy.le) (show 0 ≤ y + x by omega)]
    have hD₀ : 0 ≤ D := by nlinarith only [hD, hE.1, sq_nonneg y]
    obtain ⟨ha₁p, hb₁p⟩ := weight_coordinate_bounds hp₀ hQ₁ hAD hD₀ hheight h₁
    obtain ⟨ha₂p, hb₂p⟩ := weight_coordinate_bounds hp₀ hQ₂ hAD hD₀ hheight h₂
    obtain ⟨_, _, hAsq, hDsq⟩ :=
      two_weights hp hr hpr.ne hpo hro hq hqr oa₁ oa₂ ob₁ ob₂
        ⟨ha₁, ha₁p⟩ ⟨ha₂, ha₂p⟩ ⟨hb₁, hb₁p.trans hprZ⟩ ⟨hb₂, hb₂p.trans hprZ⟩ h₁ h₂
    by_contra hne
    have hEpos : 0 < E := by omega
    have hexceed := separated_squares hx hxy ha₁ hb₁ hEpos ox oy oa₁ ob₁
      (hAsq.symm.trans hA) (hDsq.symm.trans hD)
    have hupper : 2 * E * (y - x) ≤ 2 * (p : ℤ) * (y - x) :=
      mul_le_mul_of_nonneg_right (by omega) (sub_nonneg.mpr hxy.le)
    exact (not_lt_of_ge (hupper.trans hsep)) hexceed

end MO212985.TwoWeights

#print axioms MO212985.TwoWeights.two_weights
#print axioms MO212985.TwoWeights.separated_squares
#print axioms MO212985.TwoWeights.zero_excess_iff_two_weights
