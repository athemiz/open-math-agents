import Mathlib.Tactic

namespace MO212985.PreviousMass

/-- The two quadratic equations force a product with the terminal integer as a factor. -/
theorem crossed_product {x y u v D m : ℤ}
    (hx : x^2 - D*u^2 = 8*m) (hy : y^2 - D*v^2 = 8*m) :
    (x*v-y*u)*(x*v+y*u) = 8*m*(v^2-u^2) := by
  linear_combination v^2 * hx - u^2 * hy

/-- After the terminal prime is allocated, the two half-factors have fixed product. -/
theorem cofactor_product {x y u v D m V a k : ℤ} (hm : 0 < m)
    (hx : x^2 - D*u^2 = 8*m) (hy : y^2 - D*v^2 = 8*m)
    (diff : v^2-u^2 = 8*V) (ha : x*v-y*u = 2*a) (hk : x*v+y*u = 2*m*k) :
    a*k = 16*V := by
  have h := crossed_product hx hy
  rw [ha, hk, diff] at h
  have hz : m*(a*k-16*V) = 0 := by linarith only [h]
  rcases mul_eq_zero.mp hz with bad | done
  · omega
  · omega

/-- The small half of the unsplit product reveals a proper divisor by gcd. -/
theorem extracted_divisor {m small large : ℕ} (hs : 0 < small)
    (hlt : small < m) (total : m ∣ small*large) (miss : ¬ m ∣ large) :
    1 < m.gcd small ∧ m.gcd small < m ∧ m.gcd small ∣ m := by
  have noncop : ¬ m.Coprime small := fun h => miss (h.dvd_of_dvd_mul_left total)
  have pos := Nat.gcd_pos_of_pos_right m hs
  have ne : m.gcd small ≠ 1 := noncop
  have le := Nat.le_of_dvd hs (Nat.gcd_dvd_right m small)
  exact ⟨by omega, by omega, Nat.gcd_dvd_left _ _⟩

/-- A cofactor that is too close to twice its paired divisor needs a large denominator. -/
theorem denominator_bound {a k n : ℤ} (hgap : k < 2*a)
    (hn : 0 < n) (close : n*(2*a-k) ≤ a) : n ≤ a := by
  have one : 1 ≤ 2*a-k := by omega
  nlinarith only [close, mul_nonneg (le_of_lt hn) (sub_nonneg.mpr one)]

private theorem small_window :
    ∀ a : Fin 17, ∀ k : Fin 33, 29*a.val < 16*k.val → k.val < 2*a.val →
      a.val.Coprime k.val → 16 ∣ a.val*k.val → (a.val ∣ 16 ∨ k.val ∣ 16) →
      a.val = 16 ∧ k.val = 31 := by decide

/-- A prime power in the reduced lower mass forces the unique pair (16,31). -/
theorem prime_power_exception {a k q j : ℕ} (prime : q.Prime) (cop : a.Coprime k)
    (prod : a*k = 16*q^j) (lo : 29*a < 16*k) (hi : k < 2*a) :
    a = 16 ∧ k = 31 ∧ q^j = 31 := by
  have small : a ∣ 16 ∨ k ∣ 16 := by
    by_cases qa : q ∣ a
    · have qk : ¬ q ∣ k := by
        intro both
        have bad := Nat.dvd_gcd qa both
        rw [Nat.coprime_iff_gcd_eq_one.mp cop] at bad
        exact prime.not_dvd_one bad
      have c := (prime.coprime_iff_not_dvd.mpr qk).symm.pow_right j
      exact Or.inr (c.dvd_mul_right.mp (prod ▸ Nat.dvd_mul_left k a))
    · have c := (prime.coprime_iff_not_dvd.mpr qa).symm.pow_right j
      exact Or.inl (c.dvd_mul_right.mp (prod ▸ Nat.dvd_mul_right a k))
  have bound : a ≤ 16 := by
    rcases small with h | h
    · exact Nat.le_of_dvd (by decide) h
    · have hk := Nat.le_of_dvd (by decide : 0 < 16) h
      omega
  have div : 16 ∣ a*k := ⟨q^j, prod⟩
  obtain ⟨ha, hk⟩ := small_window ⟨a, by omega⟩ ⟨k, by omega⟩ lo hi cop div small
  change a = 16 at ha
  change k = 31 at hk
  refine ⟨ha, hk, ?_⟩
  rw [ha, hk] at prod
  omega

theorem norm_trace {x y u v D m : ℤ}
    (hx : x^2-D*u^2 = 8*m) (hy : y^2-D*v^2 = 8*m) :
    (x*y+D*u*v)^2 - D*(x*v+y*u)^2 = 64*m^2 := by
  linear_combination (y^2 - D*v^2)*hx + 8*m*hy

/-- Once the exceptional value has been ruled out, two different primes
divide the reduced lower mass. The exclusion of 31 is an explicit premise. -/
theorem two_prime_divisors {a k n : ℕ} (pos : 0 < n) (cop : a.Coprime k)
    (prod : a*k = 16*n) (lo : 29*a < 16*k) (hi : k < 2*a) (other : n ≠ 31) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ n ∧ q ∣ n := by
  have notpow (p j : ℕ) (hp : p.Prime) (eq : n = p^j) : False := by
    have forced := prime_power_exception hp cop (eq ▸ prod) lo hi
    exact other (eq.trans forced.2.2)
  have none : n ≠ 1 := fun eq => notpow 2 0 Nat.prime_two (by simpa using eq)
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime none
  by_contra miss
  have only : ∀ {d : ℕ}, d.Prime → d ∣ n → d = p := by
    intro d hd div
    by_contra diff
    exact miss ⟨d, p, hd, hp, diff, div, Nat.minFac_dvd n⟩
  exact notpow p _ hp (Nat.eq_prime_pow_of_unique_prime_dvd (Nat.ne_of_gt pos) only)

#print axioms crossed_product
#print axioms cofactor_product
#print axioms extracted_divisor
#print axioms denominator_bound
#print axioms prime_power_exception
#print axioms norm_trace
#print axioms two_prime_divisors

end MO212985.PreviousMass
