import NormasDoIntervaloPrimo
import BaseDaProva
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

namespace OMA.S_mo_212985.IntervalPowers

open IntervalNorms

/-- A factor coprime to its complementary factor cannot have Jacobi symbol −1 at 2. -/
theorem coprime_norm_factor_not_negative {m r : ℕ} {x y : ℤ}
    (hm : 0 < m) (hr : 0 < r) (cop : m.Coprime r)
    (eq : lowerNorm x y = (m : ℤ) * r) : jacobiSym 2 m ≠ -1 := by
  induction m using Nat.strong_induction_on generalizing r x y with
  | h m ih =>
    intro negative
    obtain ⟨q, prime, qm, jq⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one negative
    let _ : Fact q.Prime := ⟨prime⟩
    have qNorm : (q : ℤ) ∣ lowerNorm x y := by
      rw [eq]
      exact dvd_mul_of_dvd_left (by exact_mod_cast qm) _
    have opposite : (q : ℤ) ∣ y ^ 2 - 2 * x ^ 2 := by
      rw [show y ^ 2 - 2 * x ^ 2 = -lowerNorm x y by unfold lowerNorm; ring]
      exact (Int.dvd_neg).2 qNorm
    obtain ⟨hy, hx⟩ := jacobiSym.prime_dvd_of_eq_neg_one jq opposite
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    have scale : lowerNorm x y = (q : ℤ) ^ 2 * lowerNorm a b := by
      rw [ha, hb]
      unfold lowerNorm
      ring
    have qSquareProduct : q ^ 2 ∣ m * r := by
      have divInt : (q : ℤ) ^ 2 ∣ (m : ℤ) * r := ⟨lowerNorm a b, eq.symm.trans scale⟩
      exact_mod_cast divInt
    have qCoprime : q.Coprime r := cop.coprime_dvd_left qm
    obtain ⟨m', hm'⟩ := (qCoprime.pow_left 2).dvd_of_dvd_mul_right qSquareProduct
    have m'ne : m' ≠ 0 := by
      intro hzero
      simp [hm', hzero] at hm
    have m'pos := Nat.pos_of_ne_zero m'ne
    have strictly : m' < m := by
      have qbig := prime.one_lt
      have g : 1 < q ^ 2 := by nlinarith
      rw [hm']
      exact lt_mul_of_one_lt_left m'pos g
    have smallerCop : m'.Coprime r := cop.coprime_dvd_left ⟨q ^ 2, by rw [hm']; ring⟩
    have smallEq : lowerNorm a b = (m' : ℤ) * r := by
      have qne : (q : ℤ) ≠ 0 := by exact_mod_cast prime.ne_zero
      apply mul_left_cancel₀ (pow_ne_zero 2 qne)
      calc
        _ = lowerNorm x y := scale.symm
        _ = (m : ℤ) * r := eq
        _ = _ := by rw [hm']; push_cast; ring
    apply ih m' strictly m'pos hr smallerCop smallEq
    rw [hm', jacobiSym.mul_right' 2 (pow_ne_zero 2 prime.ne_zero) m'ne,
      jacobiSym.pow_right, jq] at negative
    simpa using negative

theorem reject_coprime_norm_factor {m r : ℕ} {x y : ℤ}
    (hm : 0 < m) (hr : 0 < r) (cop : m.Coprime r) (eq : lowerNorm x y = (m : ℤ) * r)
    (res : m % 8 = 3 ∨ m % 8 = 5) : False := by
  have odd : Odd m := Nat.odd_iff.mpr (by omega)
  apply coprime_norm_factor_not_negative hm hr cop eq
  rw [jacobiSym.at_two odd, ZMod.χ₈_nat_eq_if_mod_eight]
  rcases res with h | h <;> simp [h, Nat.odd_iff.mp odd]

/-- Every positive exponent divisible by four has explicit odd, increasing centers. -/
theorem centers_for_multiple_of_four (d : ℕ) (positive : 0 < d) :
    ∃ x y : ℤ, Odd x ∧ Odd y ∧ 0 < x ∧ x < y ∧ lowerNorm x y = (2 : ℤ) ^ (4 * d) + 1 := by
  let r : ℤ := 2 ^ d
  have rp : 0 < r := by dsimp [r]; positivity
  have re : Even r := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero positive.ne'
    refine ⟨(2 : ℤ) ^ j, ?_⟩
    dsimp [r]
    rw [pow_succ]
    ring
  have aEven : Even (r ^ 2) := re.pow_of_ne_zero (by decide)
  have xOdd : Odd (r ^ 2 + 1 + r) := by
    have h := (aEven.add re).add_one
    convert h using 1; ring
  have yOdd : Odd (r ^ 2 + 1 + 2 * r) := by
    have h := (aEven.add (even_two.mul_right r)).add_one
    convert h using 1; ring
  refine ⟨r^2 + 1 + r, r^2 + 1 + 2*r, xOdd, yOdd, by positivity, by linarith, ?_⟩
  unfold lowerNorm
  have fourth : r ^ 4 = (2 : ℤ) ^ (4 * d) := by rw [show r = (2 : ℤ)^d from rfl, ← pow_mul, mul_comm]
  nlinarith only [fourth]

theorem exceptional_centers_at_three :
    Odd (15 : ℤ) ∧ Odd (21 : ℤ) ∧ lowerNorm 15 21 = (2 : ℤ)^3 + 1 := by decide

theorem exceptional_centers_at_ten :
    Odd (45 : ℤ) ∧ Odd (55 : ℤ) ∧ lowerNorm 45 55 = (2 : ℤ)^10 + 1 := by decide

private theorem linear_power {R : Type*} [CommRing R] (z : R) (zero : z ^ 2 = 0) (n : ℕ) :
    (1 + z) ^ n = 1 + (n : R) * z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, Nat.cast_succ]
    linear_combination (n : R) * zero

private theorem odd_binomial_mod_square {q a k : ℕ} (odd : Odd k)
    (base : (a : ZMod (q^2)) = -1 + (q : ZMod (q^2))) :
    ((a ^ k + 1 : ℕ) : ZMod (q^2)) = ((q * k : ℕ) : ZMod (q^2)) := by
  have qSquare : (q : ZMod (q^2)) ^ 2 = 0 := by
    exact (Nat.cast_pow q 2).symm.trans (ZMod.natCast_self (q^2))
  have zero : (-(q : ZMod (q^2))) ^ 2 = 0 := by simpa using qSquare
  push_cast
  rw [base, show -1 + (q : ZMod (q^2)) = -(1 + -(q : ZMod (q^2))) by ring,
    odd.neg_pow, linear_power _ zero]
  ring

private theorem reject_single_inert {q n : ℕ} {x y : ℤ} (prime : q.Prime)
    (nonsquare : ¬ ∃ a : ZMod q, a^2 = 2) (divides : q ∣ n) (noSquare : ¬ q^2 ∣ n)
    (eq : lowerNorm x y = n) : False := by
  have divInt : (q : ℤ) ∣ lowerNorm x y := by rw [eq]; exact_mod_cast divides
  have sqInt := inert_sq_dvd_lowerNorm prime nonsquare divInt
  rw [eq] at sqInt
  exact noSquare (by exact_mod_cast sqInt)

theorem three_must_divide_odd_exponent {k : ℕ} {x y : ℤ} (odd : Odd k)
    (norm : lowerNorm x y = (2 : ℤ)^k+1) : 3 ∣ k := by
  have h := odd_binomial_mod_square (q:=3) (a:=2) odd (by decide)
  have rem : (2^k+1 : ℕ) % 9 = (3*k) % 9 := (ZMod.natCast_eq_natCast_iff' _ _ 9).mp h
  have eq : lowerNorm x y = ((2^k+1 : ℕ) : ℤ) := by push_cast; exact norm
  by_contra! no
  exact reject_single_inert (q:=3) (by decide) (by decide) (by omega) (by omega) eq

theorem five_must_divide_odd_half_exponent {k : ℕ} {x y : ℤ} (odd : Odd k)
    (norm : lowerNorm x y = (4 : ℤ)^k+1) : 5 ∣ k := by
  have h := odd_binomial_mod_square (q:=5) (a:=4) odd (by decide)
  have rem : (4^k+1 : ℕ) % 25 = (5*k) % 25 := (ZMod.natCast_eq_natCast_iff' _ _ 25).mp h
  have eq : lowerNorm x y = ((4^k+1 : ℕ) : ℤ) := by push_cast; exact norm
  by_contra! no
  exact reject_single_inert (q:=5) (by decide) (by decide) (by omega) (by omega) eq

private theorem reject_cyclotomic_factor {q F r : ℕ} {x y : ℤ}
    (kind : q = 3 ∨ q = 5) (rpos : 0 < r)
    (remainder : F % q^2 = q) (mod8 : F % 8 = 1)
    (value_at_negative_one : (r : ℤ) ∣ (F : ℤ) - q)
    (norm : lowerNorm x y = (r : ℤ) * F) : False := by
  have prime : q.Prime := by rcases kind with rfl | rfl <;> decide
  have qF : q ∣ F := by rcases kind with rfl | rfl <;> omega
  obtain ⟨m, product⟩ := qF
  have qnM : ¬ q ∣ m := by
    rintro ⟨n, hn⟩
    have qSq : q^2 ∣ F := ⟨n, by rw [product, hn]; ring⟩
    have z := Nat.mod_eq_zero_of_dvd qSq
    have qp := prime.pos
    omega
  have smallCoprime : m.Coprime q := (prime.coprime_iff_not_dvd.mpr qnM).symm
  have largeCoprime : m.Coprime r := by
    by_contra nr
    obtain ⟨p, pp, pm, pr⟩ := Nat.Prime.not_coprime_iff_dvd.mp nr
    have pF : p ∣ F := pm.trans ⟨q, by rw [product]; ring⟩
    have pFi : (p : ℤ) ∣ (F : ℤ) := by exact_mod_cast pF
    have pri : (p : ℤ) ∣ (r : ℤ) := by exact_mod_cast pr
    have hq : (p : ℤ) ∣ (q : ℤ) := by
      simpa using dvd_sub pFi (pri.trans value_at_negative_one)
    have hqN : p ∣ q := by exact_mod_cast hq
    rcases (Nat.dvd_prime prime).mp hqN with one | rfl
    · exact pp.ne_one one
    · exact qnM pm
  have modm : m % 8 = q := by rcases kind with rfl | rfl <;> omega
  have mpos : 0 < m := by have := prime.pos; omega
  have norm' : lowerNorm x y = (m : ℤ) * (q * r : ℕ) := by
    rw [norm, product]
    push_cast
    ring
  exact reject_coprime_norm_factor mpos (Nat.mul_pos prime.pos rpos)
    (smallCoprime.mul_right largeCoprime) norm' (by rcases kind with rfl | rfl <;> simp [modm])

private theorem remainder_of_cast_eq {F c m : ℕ} {z : ℤ}
    (eq : (F : ℤ) = c + (m : ℤ) * z) : F % m = c % m := by
  have h : (c : ℤ) ≡ (F : ℤ) [ZMOD (m : ℤ)] :=
    Int.modEq_iff_dvd.mpr ⟨z, by linarith only [eq]⟩
  exact (Int.natCast_modEq_iff.mp h).symm

private theorem reject_cubic_of_even_base {s : ℕ} {x y : ℤ}
    (spos : 0 < s) (eight : 8 ∣ s) (three : 3 ∣ s+1)
    (norm : lowerNorm x y = (s : ℤ)^3+1) : False := by
  let F := s*(s-1)+1
  have F_eq : (F : ℤ) = (s : ℤ)^2-s+1 := by
    simp only [F, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
      Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr spos.ne')]
    ring
  obtain ⟨v, hv⟩ := three
  obtain ⟨w, hw⟩ := eight
  have hv' : (s : ℤ)+1 = 3*v := by exact_mod_cast hv
  have hw' : (s : ℤ) = 8*w := by exact_mod_cast hw
  have rem9 : F % 9 = 3 := by
    simpa using (remainder_of_cast_eq (m:=9) (c:=3) (z:=(v:ℤ)^2-v) (F:=F) (by
      rw [F_eq, show (s : ℤ) = 3*v-1 by linarith only [hv']]
      push_cast
      ring))
  have rem8 : F % 8 = 1 := by
    simpa using (remainder_of_cast_eq (m:=8) (c:=1) (z:=8*(w:ℤ)^2-w) (F:=F) (by
      rw [F_eq, hw']
      push_cast
      ring))
  refine reject_cyclotomic_factor (q:=3) (F:=F) (r:=s+1) (x:=x) (y:=y) (Or.inl rfl)
    (Nat.succ_pos s) rem9 rem8 ?_ ?_
  · refine ⟨(s : ℤ) - 2, ?_⟩
    rw [F_eq]
    push_cast
    ring
  · rw [norm, F_eq]
    push_cast
    ring

private theorem reject_quintic_of_even_base {s : ℕ} {x y : ℤ}
    (spos : 0 < s) (eight : 8 ∣ s) (five : 5 ∣ s+1)
    (norm : lowerNorm x y = (s : ℤ)^5+1) : False := by
  let F := s^3*(s-1) + s*(s-1) + 1
  have F_eq : (F : ℤ) = (s : ℤ)^4-(s : ℤ)^3+(s : ℤ)^2-s+1 := by
    simp only [F, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one,
      Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr spos.ne')]
    ring
  obtain ⟨v, hv⟩ := five
  obtain ⟨w, hw⟩ := eight
  have hv' : (s : ℤ)+1 = 5*v := by exact_mod_cast hv
  have hw' : (s : ℤ) = 8*w := by exact_mod_cast hw
  have rem25 : F % 25 = 5 := by
    simpa using (remainder_of_cast_eq (m:=25) (c:=5)
      (z:=-2*(v:ℤ)+10*(v:ℤ)^2-25*(v:ℤ)^3+25*(v:ℤ)^4) (F:=F) (by
      rw [F_eq, show (s : ℤ) = 5*v-1 by linarith only [hv']]
      push_cast
      ring))
  have rem8 : F % 8 = 1 := by
    simpa using (remainder_of_cast_eq (m:=8) (c:=1)
      (z:=512*(w:ℤ)^4-64*(w:ℤ)^3+8*(w:ℤ)^2-w) (F:=F) (by
      rw [F_eq, hw']
      push_cast
      ring))
  refine reject_cyclotomic_factor (q:=5) (F:=F) (r:=s+1) (x:=x) (y:=y) (Or.inr rfl)
    (Nat.succ_pos s) rem25 rem8 ?_ ?_
  · refine ⟨(s : ℤ)^3-2*(s : ℤ)^2+3*s-4, ?_⟩
    rw [F_eq]
    push_cast
    ring
  · rw [norm, F_eq]
    push_cast
    ring

private theorem eight_dvd_power (a m : ℕ) (base : 8 ∣ a^3) (exponent : 3 ≤ m) :
    8 ∣ a^m := by
  rw [show m = 3+(m-3) by omega, pow_add]
  exact dvd_mul_of_dvd_left base _

private theorem dvd_odd_power_add_one {a q m : ℕ} (odd : Odd m)
    (base : (a : ZMod q) = -1) : q ∣ a^m+1 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [base, odd.neg_one_pow, neg_add_cancel]

/-- The odd norm attached to a dyadic prime interval only permits these exponents. -/
theorem dyadic_lower_norm_exponent {x y : ℤ} {k : ℕ}
    (norm : lowerNorm x y = (2 : ℤ)^k+1) :
    k = 3 ∨ k = 10 ∨ 4 ∣ k := by
  by_cases h4 : 4 ∣ k
  · exact Or.inr (Or.inr h4)
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | odd
  · have km : k = 2*m := by omega
    have mo : Odd m := Nat.odd_iff.mpr (by omega)
    have norm4 : lowerNorm x y = (4 : ℤ)^m+1 := by
      rw [norm, km, pow_mul]
      norm_num
    obtain ⟨n, hn⟩ := five_must_divide_odd_half_exponent mo norm4
    by_cases n1 : n = 1
    · exact Or.inr (Or.inl (by omega))
    have nOdd : Odd n := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp mo; omega)
    have large : 3 ≤ n := by have := Nat.odd_iff.mp nOdd; omega
    have nt : m = n*5 := by omega
    exact False.elim (reject_quintic_of_even_base (s:=4^n) (by positivity)
      (eight_dvd_power 4 n (by decide) large)
      (dvd_odd_power_add_one nOdd (by decide : (4 : ZMod 5) = -1)) (by
        rw [norm4, nt, pow_mul]
        push_cast
        rfl))
  · obtain ⟨m, hm⟩ := three_must_divide_odd_exponent odd norm
    by_cases m1 : m = 1
    · exact Or.inl (by omega)
    have mo : Odd m := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp odd; omega)
    have large : 3 ≤ m := by have := Nat.odd_iff.mp mo; omega
    have kt : k = m*3 := by omega
    exact False.elim (reject_cubic_of_even_base (s:=2^m) (by positivity)
      (eight_dvd_power 2 m (by decide) large)
      (dvd_odd_power_add_one mo (by decide : (2 : ZMod 3) = -1)) (by
        rw [norm, kt, pow_mul]
        push_cast
        rfl))

open Progress in
/-- Applied to the official prefix sums, the interval sum can be dyadic only
at the two small algebraic exceptions or at an exponent congruent to 1 mod 4. -/
theorem official_dyadic_prime_interval {t B p e : ℕ}
    (triangular_hit : total (t : ℤ) = primes (p : ℤ))
    (nonprime_hit : others (B : ℤ) = primes (p : ℤ))
    (dyadic : primes (p : ℤ) - primes (B : ℤ) = (2 : ℤ)^e) :
    e = 0 ∨ e = 7 ∨ e % 4 = 1 := by
  have first : (2 * (t : ℤ) + 1) ^ 2 = 8 * primes (p : ℤ) + 1 := by
    nlinarith only [twice_total t, triangular_hit]
  have second : (2 * (B : ℤ) + 1) ^ 2 =
      8 * (primes (p : ℤ) + primes (B : ℤ)) + 1 := by
    nlinarith only [twice_total B, partition (B : ℤ), nonprime_hit]
  have hn : lowerNorm (2*(t:ℤ)+1) (2*(B:ℤ)+1) = (2:ℤ)^(e+3)+1 := by
    rw [← (interval_norm_identities first second).1, dyadic, pow_add]
    ring
  rcases dyadic_lower_norm_exponent hn with h | h | h <;> omega

#print axioms reject_coprime_norm_factor
#print axioms centers_for_multiple_of_four
#print axioms three_must_divide_odd_exponent
#print axioms five_must_divide_odd_half_exponent
#print axioms dyadic_lower_norm_exponent
#print axioms official_dyadic_prime_interval

end OMA.S_mo_212985.IntervalPowers
