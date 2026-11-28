import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace OMA.S_mo_212985.IntervalNorms

def lowerNorm (x y : ℤ) : ℤ := 2 * x ^ 2 - y ^ 2

def upperNorm (x y : ℤ) : ℤ := lowerNorm y x

/-- The two signed offsets from the hypothesized triangular pair are
quadratic norm forms in their two square roots. -/
theorem interval_norm_identities {x y Y U : ℤ}
    (first : x ^ 2 = 8 * Y + 1) (second : y ^ 2 = 8 * (Y + U) + 1) :
    8 * (Y - U) + 1 = lowerNorm x y ∧
      8 * (Y + 2 * U) + 1 = upperNorm x y := by
  simp only [upperNorm, lowerNorm]
  constructor
  · linear_combination second - 2 * first
  · linear_combination first - 2 * second

private theorem zero_pair_of_nonsquare {K : Type*} [Field K] {x y : K}
    (nonsquare : ¬ ∃ r : K, r ^ 2 = 2)
    (vanish : 2 * x ^ 2 - y ^ 2 = 0) : x = 0 ∧ y = 0 := by
  by_cases hx : x = 0
  · refine ⟨hx, sq_eq_zero_iff.mp ?_⟩
    rw [hx] at vanish
    simpa using (sub_eq_zero.mp vanish).symm
  · exfalso
    apply nonsquare
    refine ⟨y / x, ?_⟩
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hx)]
    exact (sub_eq_zero.mp vanish).symm

private theorem square_of_common_divisor {q x y : ℤ} (hx : q ∣ x) (hy : q ∣ y) :
    q ^ 2 ∣ lowerNorm x y := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨lowerNorm a b, by unfold lowerNorm; ring⟩

/-- A prime at which 2 is not a square can divide the lower norm exactly
when it divides both coordinates. -/
theorem inert_dvd_lowerNorm_iff {q : ℕ} (prime : q.Prime)
    (nonsquare : ¬ ∃ r : ZMod q, r ^ 2 = 2) (x y : ℤ) :
    ((q : ℤ) ∣ lowerNorm x y) ↔ ((q : ℤ) ∣ x) ∧ ((q : ℤ) ∣ y) := by
  let _ : Fact q.Prime := ⟨prime⟩
  constructor
  · intro divides
    have cast_zero := (ZMod.intCast_zmod_eq_zero_iff_dvd (lowerNorm x y) q).mpr divides
    have vanish : (2 : ZMod q) * (x : ZMod q) ^ 2 - (y : ZMod q) ^ 2 = 0 := by
      simpa only [lowerNorm, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
        using cast_zero
    obtain ⟨zero_x, zero_y⟩ := zero_pair_of_nonsquare nonsquare vanish
    exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd x q).mp zero_x,
      (ZMod.intCast_zmod_eq_zero_iff_dvd y q).mp zero_y⟩
  · rintro ⟨hx, hy⟩
    have q_sq : (q : ℤ) ∣ (q : ℤ) ^ 2 := ⟨(q : ℤ), by ring⟩
    exact q_sq.trans (square_of_common_divisor hx hy)

theorem inert_dvd_upperNorm_iff {q : ℕ} (prime : q.Prime)
    (nonsquare : ¬ ∃ r : ZMod q, r ^ 2 = 2) (x y : ℤ) :
    ((q : ℤ) ∣ upperNorm x y) ↔ ((q : ℤ) ∣ x) ∧ ((q : ℤ) ∣ y) :=
  (inert_dvd_lowerNorm_iff prime nonsquare y x).trans and_comm

/-- An inert prime divisor of either norm has its square as a divisor. -/
theorem inert_sq_dvd_lowerNorm {q : ℕ} {x y : ℤ} (prime : q.Prime)
    (nonsquare : ¬ ∃ r : ZMod q, r ^ 2 = 2) (divides : (q : ℤ) ∣ lowerNorm x y) :
    (q : ℤ) ^ 2 ∣ lowerNorm x y := by
  obtain ⟨hx, hy⟩ := (inert_dvd_lowerNorm_iff prime nonsquare x y).mp divides
  exact square_of_common_divisor hx hy

theorem inert_sq_dvd_upperNorm {q : ℕ} {x y : ℤ} (prime : q.Prime)
    (nonsquare : ¬ ∃ r : ZMod q, r ^ 2 = 2) (divides : (q : ℤ) ∣ upperNorm x y) :
    (q : ℤ) ^ 2 ∣ upperNorm x y :=
  inert_sq_dvd_lowerNorm prime nonsquare divides

theorem inert_does_not_divide_primitive {q : ℕ} {x y : ℤ} (prime : q.Prime)
    (nonsquare : ¬ ∃ r : ZMod q, r ^ 2 = 2) (primitive : Int.gcd x y = 1) :
    (¬ (q : ℤ) ∣ lowerNorm x y) ∧ (¬ (q : ℤ) ∣ upperNorm x y) := by
  have impossible (h : ((q : ℤ) ∣ x) ∧ ((q : ℤ) ∣ y)) : False := by
    have divides := Int.dvd_gcd h.1 h.2
    rw [primitive] at divides
    exact prime.not_dvd_one divides
  exact ⟨fun h => impossible ((inert_dvd_lowerNorm_iff prime nonsquare x y).mp h),
    fun h => impossible ((inert_dvd_upperNorm_iff prime nonsquare x y).mp h)⟩

private theorem three_nonsquare : ¬ ∃ r : ZMod 3, r ^ 2 = 2 := by decide

/-- The two norms on a primitive pair are coprime. The only apparent
exception in the linear combinations is 3, where 2 is not a square. -/
theorem primitive_norms_coprime {x y : ℤ} (primitive : Int.gcd x y = 1) :
    Int.gcd (lowerNorm x y) (upperNorm x y) = 1 := by
  let d := Int.gcd (lowerNorm x y) (upperNorm x y)
  have dl : (d : ℤ) ∣ lowerNorm x y := Int.gcd_dvd_left _ _
  have du : (d : ℤ) ∣ upperNorm x y := Int.gcd_dvd_right _ _
  have dx : (d : ℤ) ∣ 3 * x ^ 2 := by
    rw [show 3 * x ^ 2 = 2 * lowerNorm x y + upperNorm x y by
      simp only [upperNorm, lowerNorm]
      ring]
    exact dvd_add (dvd_mul_of_dvd_right dl 2) du
  have dy : (d : ℤ) ∣ 3 * y ^ 2 := by
    rw [show 3 * y ^ 2 = lowerNorm x y + 2 * upperNorm x y by
      simp only [upperNorm, lowerNorm]
      ring]
    exact dvd_add dl (dvd_mul_of_dvd_right du 2)
  have dg := Int.dvd_gcd dx dy
  rw [Int.gcd_mul_left, Int.pow_gcd_pow, primitive] at dg
  have divides : d ∣ 3 := by simpa using dg
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp divides with one | three
  · exact one
  · rw [three] at dl
    exact ((inert_does_not_divide_primitive (by decide) three_nonsquare primitive).1 dl).elim

/-- The common factor of the two norm forms is precisely the square of the
common factor of their two coordinates. -/
theorem gcd_norms (x y : ℤ) :
    Int.gcd (lowerNorm x y) (upperNorm x y) = (Int.gcd x y) ^ 2 := by
  by_cases zero : Int.gcd x y = 0
  · obtain ⟨hx, hy⟩ := Int.gcd_eq_zero_iff.mp zero
    simp [hx, hy, lowerNorm, upperNorm]
  · obtain ⟨a, b, primitive, hx, hy⟩ := Int.exists_gcd_one (Nat.pos_of_ne_zero zero)
    let g := Int.gcd x y
    have scale (m n : ℤ) :
        lowerNorm (m * (g : ℤ)) (n * (g : ℤ)) = (g : ℤ) ^ 2 * lowerNorm m n := by
      unfold lowerNorm
      ring
    have lower : lowerNorm x y = (g : ℤ) ^ 2 * lowerNorm a b :=
      (congrArg₂ lowerNorm hx hy).trans (scale a b)
    have upper : upperNorm x y = (g : ℤ) ^ 2 * upperNorm a b :=
      (congrArg₂ upperNorm hx hy).trans (scale b a)
    rw [lower, upper, Int.gcd_mul_left, primitive_norms_coprime primitive]
    simp [g]

/-- For the exact prefix-sum values at p = 8539, the lower norm would
have a simple factor 5. -/
theorem reject_8539 {x y : ℤ}
    (first : x ^ 2 = 8 * 4218060 + 1)
    (second : y ^ 2 = 8 * (4218060 + 633492) + 1) : False := by
  have h := (interval_norm_identities first second).1
  have divides : (5 : ℤ) ∣ lowerNorm x y := by rw [← h]; decide
  have square := inert_sq_dvd_lowerNorm (by decide : Nat.Prime 5)
    (by decide : ¬ ∃ r : ZMod 5, r ^ 2 = 2) divides
  rw [← h] at square
  exact (by decide : ¬ (5 : ℤ) ^ 2 ∣ 8 * (4218060 - 633492) + 1) square

/-- The putative norms at p = 1207429 have gcd 27, which is not a square. -/
theorem reject_1207429 {x y : ℤ}
    (first : x ^ 2 = 8 * 54047322253 + 1)
    (second : y ^ 2 = 8 * (54047322253 + 4811907078) + 1) : False := by
  obtain ⟨hl, hu⟩ := interval_norm_identities first second
  have h := gcd_norms x y
  rw [← hl, ← hu] at h
  have common : Int.gcd (8 * (54047322253 - 4811907078) + 1)
      (8 * (54047322253 + 2 * 4811907078) + 1) = 27 := by decide
  rw [common] at h
  have residue := congrArg (fun z : ℕ => (z : ZMod 4)) h.symm
  have nonsquare : ¬ ∃ r : ZMod 4, r ^ 2 = 3 := by decide
  have cast_value : (27 : ZMod 4) = 3 := by decide
  apply nonsquare
  refine ⟨(Int.gcd x y : ZMod 4), ?_⟩
  simpa only [Nat.cast_pow, Nat.cast_ofNat, cast_value] using residue

#print axioms interval_norm_identities
#print axioms inert_sq_dvd_lowerNorm
#print axioms gcd_norms
#print axioms reject_8539
#print axioms reject_1207429

end OMA.S_mo_212985.IntervalNorms
