import BaseDaProva

namespace OMA.S_mo_212985.SmallSignedRemainders

open OMA.S_mo_212985.Progress

/-- A positive generator of the common divisors of x and y. -/
def GcdWitness (g x y : ℤ) : Prop :=
  0 < g ∧ ∀ d : ℤ, (d ∣ x ∧ d ∣ y) ↔ d ∣ g

/-- The integer recurrence obtained by reversing a Vieta step. -/
def lucas (n : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | m+2 => n * lucas n (m+1) - lucas n m

/-- Integral Vieta descent in the optimal open interval between 2-n and 2+n. -/
theorem vieta_orbit (n K x y : ℤ) (hn : 2 ≤ n) (left : 2-n < K) (right : K < n+2)
    (hx : 0 < x) (hxy : x ≤ y) (equation : x^2+y^2-K = n*x*y) :
    ∃ g : ℤ, K = g^2 ∧ GcdWitness g x y ∧
      ∃ m : ℕ, x = g * lucas n (m+1) ∧ y = g * lucas n (m+2) := by
  let z := n*x-y
  have swap : y+z = n*x := by dsimp [z]; ring
  have product : y*z = x^2-K := by dsimp [z]; nlinarith only [equation]
  have gap : (y-x)*(z-x) = (2-n)*x^2-K := by
    calc (y-x)*(z-x) = y*z - x*(y+z) + x^2 := by ring
         _ = _ := by rw [swap, product]; ring
  have xsq : 1 ≤ x^2 := by nlinarith only [mul_nonneg (by omega : 0 ≤ x-1) (by omega : 0 ≤ x+1)]
  have zlt : z < x := by
    by_contra! hz
    have hg := mul_nonneg (by omega : 0 ≤ y-x) (by omega : 0 ≤ z-x)
    nlinarith only [gap, hg, left, mul_nonneg (by omega : 0 ≤ n-2) (by omega : 0 ≤ x^2-1)]
  have zge : 0 ≤ z := by
    by_contra! hz
    have hy : n+1 ≤ y := by
      nlinarith only [swap, hz, mul_nonneg (by omega : 0 ≤ n) (by omega : 0 ≤ x-1)]
    have hp := mul_nonneg (by omega : 0 ≤ y) (by omega : 0 ≤ -z-1)
    nlinarith only [product, hp, hy, xsq, right]
  by_cases hz : z = 0
  · have hy : y = n*x := by omega
    refine ⟨x, by rw [hz, mul_zero] at product; linarith, ⟨hx, ?_⟩, 0, ?_, ?_⟩
    · intro d
      exact ⟨And.left, fun hd => ⟨hd, hy ▸ dvd_mul_of_dvd_right hd n⟩⟩
    · simp [lucas]
    · simp [lucas, hy, mul_comm]
  · have next : z^2+x^2-K = n*z*x := by
      calc z^2+x^2-K = z*(y+z) := by nlinarith only [product]
           _ = _ := by rw [swap]; ring
    obtain ⟨g, hg, ⟨pos, common⟩, m, r0, r1⟩ :=
      vieta_orbit n K z x hn left right (by omega) (by omega) next
    have hy : y = n*x-z := by omega
    refine ⟨g, hg, ⟨pos, ?_⟩, m+1, r1, ?_⟩
    · intro d
      rw [← common d]
      constructor
      · rintro ⟨dx, dy⟩
        exact ⟨dvd_sub (dvd_mul_of_dvd_right dx n) dy, dx⟩
      · rintro ⟨dz, dx⟩
        exact ⟨dx, hy ▸ dvd_sub (dvd_mul_of_dvd_right dx n) dz⟩
    · change y = g * (n * lucas n (m+2) - lucas n (m+1))
      rw [hy, r0, r1]
      ring
termination_by x.toNat
decreasing_by omega

/-- Every sufficiently small signed remainder of a genuine lower hit is fixed by its gcd. -/
theorem quarter_remainder {t B : ℕ} {j D : ℤ} (order : t < B)
    (lower : total t = others B) (repr : 4 * total t = j * primes B + D)
    (nonneg : 0 ≤ j) (left : -j < 2*D+1) (right : 2*D+1 < j+4) :
    ∃ g : ℤ, 2*D+1 = g^2 ∧ GcdWitness g ((B : ℤ)-t) ((B : ℤ)+t+1) ∧
      ∃ m : ℕ, (B : ℤ)-t = g * lucas (j+2) (m+1) ∧
        (B : ℤ)+t+1 = g * lucas (j+2) (m+2) := by
  let h := (B : ℤ)-t
  let J := (B : ℤ)+t+1
  have prod : h*J = 2 * primes B := by
    dsimp [h,J]
    nlinarith only [partition (B : ℤ), twice_total B, twice_total t, lower]
  have disc : (J-h)^2 = 8 * total t + 1 := by
    dsimp [J,h]
    nlinarith only [twice_total t]
  have eqn : h^2+J^2-(2*D+1) = (j+2)*h*J := by
    calc h^2+J^2-(2*D+1) = (J-h)^2+2*(h*J)-(2*D+1) := by ring
         _ = (j+2)*(h*J) := by rw [disc, prod]; nlinarith only [repr]
         _ = _ := by ring
  exact vieta_orbit (j+2) (2*D+1) h J (by omega) (by omega) (by omega)
    (by dsimp [h]; omega) (by dsimp [h,J]; omega) eqn

/-- The specialization to integer multiples of the lower prime sum. -/
theorem signed_remainder {t B : ℕ} {k r : ℤ} (order : t < B)
    (lower : total t = others B) (repr : total t = k * primes B + r)
    (size : 2 * |r| ≤ k) :
    ∃ g : ℤ, 8*r+1 = g^2 ∧ GcdWitness g ((B : ℤ)-t) ((B : ℤ)+t+1) ∧
      ∃ m : ℕ, (B : ℤ)-t = g * lucas (4*k+2) (m+1) ∧
        (B : ℤ)+t+1 = g * lucas (4*k+2) (m+2) := by
  have hi := le_abs_self r
  have lo := neg_le_abs r
  have pos := abs_nonneg r
  have scaled : 4 * total t = (4*k) * primes B + (4*r) := by rw [repr]; ring
  obtain ⟨g, hg, cop, orbit⟩ := quarter_remainder order lower scaled (by omega)
    (by omega) (by omega)
  exact ⟨g, by omega, cop, orbit⟩

/-- At least the smaller primitive factor survives removal of any prime power. -/
theorem primitive_cofactor {u v M p a : ℕ} (order : u ≤ v) (pos : 0 < M)
    (prime : p.Prime) (primitive : u.Coprime v) (divides : u*v ∣ (2*M)*p^a) :
    u ≤ 2*M := by
  have strip : ∀ w : ℕ, w ∣ u*v → ¬p ∣ w → w ≤ 2*M := by
    intro w hw hno
    have cop : w.Coprime p := (prime.coprime_iff_not_dvd.mpr hno).symm
    have cpow : w.Coprime (p^a) := Nat.Coprime.pow_right _ cop
    exact Nat.le_of_dvd (by omega) (cpow.dvd_of_dvd_mul_right (hw.trans divides))
  by_cases hu : p ∣ u
  · have hv : ¬p ∣ v := by
      intro hv
      have hg := Nat.dvd_gcd hu hv
      rw [show u.gcd v = 1 from primitive] at hg
      exact prime.not_dvd_one hg
    exact order.trans (strip v (dvd_mul_left _ _) hv)
  · exact strip u (dvd_mul_right _ _) hu

/-- The whole open central interval of normalized remainders contains only zero. -/
theorem primitive_gap {x y k r : ℤ} (hx : 0 < x) (hxy : x ≤ y) (hk : 0 ≤ k)
    (coprime : GcdWitness 1 x y)
    (equation : x^2+y^2-(8*r+1) = (4*k+2)*x*y) :
    r = 0 ∨ k < 2*|r| := by
  by_cases large : k < 2*|r|
  · exact Or.inr large
  · left
    have hi := le_abs_self r
    have lo := neg_le_abs r
    obtain ⟨g, hg, gc, _⟩ := vieta_orbit (4*k+2) (8*r+1) x y
      (by omega) (by omega) (by omega) hx hxy equation
    have one : g ∣ (1 : ℤ) := (coprime.2 g).mp ((gc.2 g).mpr (dvd_refl g))
    have hle : g ≤ 1 := Int.le_of_dvd (by decide) one
    have heq : g = 1 := by have hpos := gc.1; omega
    rw [heq] at hg
    norm_num at hg
    omega

#print axioms primitive_cofactor
#print axioms primitive_gap
#print axioms vieta_orbit
#print axioms quarter_remainder
#print axioms signed_remainder

end OMA.S_mo_212985.SmallSignedRemainders
