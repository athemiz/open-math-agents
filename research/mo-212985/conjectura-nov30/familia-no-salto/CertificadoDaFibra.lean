import Mathlib.Tactic

namespace MO212985.FiberCertificate

def cubic (a b x : ℤ) : ℤ := x * (x + a) * (x + b)

def doublingNumerator (a b x y : ℤ) : ℤ :=
  (3*x^2 + 2*(a+b)*x + a*b)^2 - 4*y^2*(a+b+2*x)

/-- The proposed integer point lies on the specified cubic. -/
theorem fiber_point_on_curve {A C g H : ℤ}
    (hH : H^2 = (A+8*g)*(C+8*g)) :
    (8*g^2*H)^2 = cubic (2*g*A) (2*g*C) (16*g^2) := by
  rw [show (8*g^2*H)^2 = 64*g^4*H^2 by ring, hH]
  unfold cubic
  ring

/-- The tangent formula simplifies on a point of the cubic. -/
theorem doubling_numerator_on_curve {a b x y : ℤ} (hy : y^2 = cubic a b x) :
    doublingNumerator a b x y = (x^2-a*b)^2 := by
  unfold doublingNumerator
  rw [hy]
  unfold cubic
  ring

/-- The doubled abscissa identity over the integers, before division. -/
theorem fiber_doubling_cross {A C g H : ℤ}
    (hH : H^2 = (A+8*g)*(C+8*g)) :
    doublingNumerator (2*g*A) (2*g*C) (16*g^2) (8*g^2*H) *
        (16*((A+8*g)*(C+8*g))) =
      (64*g^2-A*C)^2 * (4*(8*g^2*H)^2) := by
  rw [doubling_numerator_on_curve (fiber_point_on_curve hH), ← hH]
  ring

/-- The corresponding rational identity when the tangent denominator is nonzero. -/
theorem fiber_doubling_fraction {A C g H : ℤ} (hg : g ≠ 0) (hH0 : H ≠ 0)
    (hH : H^2 = (A+8*g)*(C+8*g)) :
    ((doublingNumerator (2*g*A) (2*g*C) (16*g^2) (8*g^2*H) : ℤ) : ℚ) /
        ((4*(8*g^2*H)^2 : ℤ) : ℚ) =
      (((64*g^2-A*C)^2 : ℤ) : ℚ) / ((16*((A+8*g)*(C+8*g)) : ℤ) : ℚ) := by
  have hy : 8*g^2*H ≠ 0 := mul_ne_zero (mul_ne_zero (by decide) (pow_ne_zero _ hg)) hH0
  have left : 4*(8*g^2*H)^2 ≠ 0 := mul_ne_zero (by decide) (pow_ne_zero _ hy)
  have right : 16*((A+8*g)*(C+8*g)) ≠ 0 := by
    rw [← hH]
    exact mul_ne_zero (by decide) (pow_ne_zero _ hH0)
  apply (div_eq_div_iff (by exact_mod_cast left) (by exact_mod_cast right)).2
  exact_mod_cast fiber_doubling_cross hH

/-- The displayed denominator has exactly four factors of two and the numerator is odd. -/
theorem fiber_doubling_parity {A C g : ℤ} (hA : Odd A) (hC : Odd C) :
    Odd ((64*g^2-A*C)^2) ∧ Odd ((A+8*g)*(C+8*g)) ∧
      (16 : ℤ) ∣ 16*((A+8*g)*(C+8*g)) ∧
      ¬ (32 : ℤ) ∣ 16*((A+8*g)*(C+8*g)) := by
  obtain ⟨n, hn⟩ := hA.mul hC
  have odd_base : Odd (64*g^2-A*C) := by
    refine ⟨32*g^2-n-1, ?_⟩
    rw [hn]
    ring
  obtain ⟨a, ha⟩ := hA
  obtain ⟨c, hc⟩ := hC
  have hX : Odd (A+8*g) := ⟨a+4*g, by rw [ha]; ring⟩
  have hV : Odd (C+8*g) := ⟨c+4*g, by rw [hc]; ring⟩
  have hXV := hX.mul hV
  refine ⟨odd_base.pow, hXV, dvd_mul_right _ _, ?_⟩
  rintro ⟨k, hk⟩
  obtain ⟨v, hv⟩ := hXV
  rw [hv] at hk
  omega

/-- The rational abscissa with the displayed odd numerator cannot be integral. -/
theorem fiber_doubling_not_integral {A C g : ℤ} (hA : Odd A) (hC : Odd C) (n : ℤ) :
    (((64*g^2-A*C)^2 : ℤ) : ℚ) / ((16*((A+8*g)*(C+8*g)) : ℤ) : ℚ) ≠ (n : ℚ) := by
  intro eq
  obtain ⟨odd_num, odd_XV, _, _⟩ := fiber_doubling_parity (g := g) hA hC
  have hXV : (A+8*g)*(C+8*g) ≠ 0 := by
    obtain ⟨k, hk⟩ := odd_XV
    omega
  have denominator : 16*((A+8*g)*(C+8*g)) ≠ 0 := mul_ne_zero (by decide) hXV
  have eqZ : (64*g^2-A*C)^2 = n * (16*((A+8*g)*(C+8*g))) := by
    exact_mod_cast (div_eq_iff (by exact_mod_cast denominator)).mp eq
  have even_num : (64*g^2-A*C)^2 = 2*(n * (8*((A+8*g)*(C+8*g)))) := by
    rw [eqZ]
    ring
  obtain ⟨k, hk⟩ := odd_num
  omega

/-- For consecutive centers two apart, the two radicands have this exact product. -/
theorem adjacent_product {x E : ℤ} :
    (x^2+8*E)*((x+2)^2+8*E) = (x*(x+2)+8*E)^2 + 32*E := by
  ring

/-- The product for a positive shift in the stated interval lies between consecutive squares. -/
theorem adjacent_product_between_squares {x E : ℤ}
    (hE : 0 < E) (hbound : 8*E ≤ x*(x+2)) :
    (x*(x+2)+8*E)^2 < (x^2+8*E)*((x+2)^2+8*E) ∧
      (x^2+8*E)*((x+2)^2+8*E) < (x*(x+2)+8*E+1)^2 := by
  rw [adjacent_product]
  constructor
  · linarith only [hE]
  · nlinarith only [hbound]

/-- In the short interval the product is an integer square precisely at the zero shift. -/
theorem adjacent_product_square_iff {x E : ℤ}
    (hx : 0 < x) (hE : 0 ≤ E) (hbound : 8*E ≤ x*(x+2)) :
    (∃ z : ℤ, z^2 = (x^2+8*E)*((x+2)^2+8*E)) ↔ E = 0 := by
  constructor
  · rintro ⟨z, hz⟩
    by_contra! ne
    obtain ⟨lo, hi⟩ := adjacent_product_between_squares (show 0 < E by omega) hbound
    let m := x*(x+2)+8*E
    have hm : 0 ≤ m := by
      dsimp [m]
      positivity
    have hsq : |z|^2 = z^2 := sq_abs z
    change m^2 < _ at lo
    change _ < (m+1)^2 at hi
    by_cases order : |z| ≤ m
    · have nonneg := mul_nonneg (sub_nonneg.mpr order) (add_nonneg hm (abs_nonneg z))
      nlinarith only [lo, hz, hsq, nonneg]
    · have order' : m+1 ≤ |z| := by omega
      have nonneg := mul_nonneg (sub_nonneg.mpr order')
        (show 0 ≤ |z|+m+1 by have := abs_nonneg z; omega)
      nlinarith only [hi, hz, hsq, nonneg]
  · intro zero
    subst E
    refine ⟨x*(x+2), ?_⟩
    ring

/-- A shift below the next triangular increment automatically satisfies the product bound. -/
theorem triangular_floor_product_square_iff {t E : ℤ}
    (ht : 0 ≤ t) (hE : 0 ≤ E) (next : E < t+1) :
    (∃ z : ℤ, z^2 = ((2*t+1)^2+8*E)*((2*t+3)^2+8*E)) ↔ E = 0 := by
  have major : 8*E ≤ (2*t+1)*(2*t+1+2) := by
    have le : E ≤ t := by omega
    nlinarith only [le, sq_nonneg t]
  have identity : 2*t+1+2 = 2*t+3 := by ring
  simpa only [identity] using adjacent_product_square_iff (by omega) hE major

#print axioms fiber_point_on_curve
#print axioms fiber_doubling_cross
#print axioms fiber_doubling_fraction
#print axioms fiber_doubling_parity
#print axioms fiber_doubling_not_integral
#print axioms adjacent_product_square_iff
#print axioms triangular_floor_product_square_iff

end MO212985.FiberCertificate
