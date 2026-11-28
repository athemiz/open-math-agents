import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace OMA.S_mo_212985.SignedCenterClasses

/-- This gap is positive already from b = 17. -/
theorem terminal_square_bound {p b : ℕ} (large : 5*b < p) (hb : 17 ≤ b) :
    4 * ((b : ℤ) + 1) * ((p : ℤ) + b + 2) < ((p : ℤ) + 1)^2 := by
  have largeZ : 5 * (b : ℤ) < p := by exact_mod_cast large
  have bZ : (17 : ℤ) ≤ b := by exact_mod_cast hb
  have first := mul_nonneg (Int.natCast_nonneg b) (show 0 ≤ (b : ℤ) - 17 by omega)
  have last := mul_nonneg (show 0 ≤ (p : ℤ) - 5*b - 1 by omega)
    (show 0 ≤ (p : ℤ) + b - 1 by omega)
  nlinarith only [first, last, bZ]

/-- The two crossed products differ by the terminal divisor times the
signed gap, with the sign determined by the common sign of the centers. -/
theorem crossed_difference {L α β : ℤ}
    (same : (0 < α ∧ 0 < β) ∨ (α < 0 ∧ β < 0)) :
    |α| * (L-β) - |β| * (L-α) = L*(α-β) ∨
      |α| * (L-β) - |β| * (L-α) = -(L*(α-β)) := by
  rcases same with ⟨a,b⟩ | ⟨a,b⟩
  · left
    rw [abs_of_pos a, abs_of_pos b]
    ring
  · right
    rw [abs_of_neg a, abs_of_neg b]
    ring

private theorem no_factor_of_two_power {e u v : ℕ} (odd_u : Odd u) (odd_v : Odd v)
    (order : v < u) (small : u+v < 2^e) (dvd : 2*2^e ∣ (u-v)*(u+v)) : False := by
  obtain ⟨r, h_u⟩ := odd_u
  obtain ⟨s, h_v⟩ := odd_v
  have gap : u-v = 2*(r-s) := by omega
  have sum_eq : u+v = 2*(r+s+1) := by omega
  have parity : Odd (r-s) ∨ Odd (r+s+1) := by
    rw [Nat.odd_iff, Nat.odd_iff]
    omega
  rcases parity with odd_gap | odd_sum
  · rw [gap, mul_assoc] at dvd
    have half := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < (2 : ℕ)) dvd
    have hd := (odd_gap.coprime_two_right.pow_right e).symm.dvd_of_dvd_mul_left half
    exact (not_le_of_gt small) (Nat.le_of_dvd (by omega) hd)
  · rw [sum_eq, mul_comm (u-v), mul_assoc] at dvd
    have half := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < (2 : ℕ)) dvd
    have hd := (odd_sum.coprime_two_right.pow_right e).symm.dvd_of_dvd_mul_left half
    have lt : u-v < 2^e := by omega
    exact (not_le_of_gt lt) (Nat.le_of_dvd (Nat.sub_pos_of_lt order) hd)

private theorem no_factor_of_twice_prime {ell u v : ℕ} (prime : ell.Prime) (odd : Odd ell)
    (odd_u : Odd u) (odd_v : Odd v) (order : v < u) (small : u+v < 2*ell)
    (dvd : ell ∣ (u-v)*(u+v)) : False := by
  have parity_u := Nat.odd_iff.mp odd_u
  have parity_v := Nat.odd_iff.mp odd_v
  have coprime := odd.coprime_two_right.symm
  rcases prime.dvd_mul.mp dvd with hd | hd
  · have two : 2 ∣ u-v := ⟨u/2-v/2, by omega⟩
    have big := coprime.mul_dvd_of_dvd_of_dvd two hd
    exact (not_le_of_gt (show u-v < 2*ell by omega))
      (Nat.le_of_dvd (Nat.sub_pos_of_lt order) big)
  · have two : 2 ∣ u+v := ⟨u/2+v/2+1, by omega⟩
    have big := coprime.mul_dvd_of_dvd_of_dvd two hd
    exact (not_le_of_gt small) (Nat.le_of_dvd (by omega) big)

private theorem no_ordered_crossings {L D u v : ℕ} (odd_D : Odd D)
    (odd_u : Odd u) (odd_v : Odd v) (order : v < u) (small : u+v < L)
    (divides : (↑(2*L) : ℤ) ∣ (D : ℤ)*((u : ℤ)^2-(v : ℤ)^2))
    (shape : (∃ e : ℕ, L = 2^e) ∨ (∃ ell : ℕ, ell.Prime ∧ Odd ell ∧ L = 2*ell ∧ ¬ell ∣ D)) :
    False := by
  have cast_product : (↑(D*((u-v)*(u+v))) : ℤ) = (D : ℤ)*((u : ℤ)^2-(v : ℤ)^2) := by
    push_cast
    rw [Nat.cast_sub order.le]
    ring
  have dvd : 2*L ∣ D*((u-v)*(u+v)) := Int.natCast_dvd_natCast.mp (cast_product ▸ divides)
  rcases shape with ⟨e, hL⟩ | ⟨ell, prime, odd, hL, unit⟩
  · rw [hL] at small dvd
    have power : 2 * 2^e = 2^(e+1) := by rw [pow_succ']
    rw [power] at dvd
    have tail := (odd_D.coprime_two_right.pow_right (e+1)).symm.dvd_of_dvd_mul_left dvd
    rw [← power] at tail
    exact no_factor_of_two_power odd_u odd_v order small tail
  · have factor : ell ∣ 2*L := ⟨4, by rw [hL]; ring⟩
    have tail := (prime.dvd_mul.mp (factor.trans dvd)).resolve_left unit
    exact no_factor_of_twice_prime prime odd odd_u odd_v order (hL ▸ small) tail

private theorem prime_unit_in_crossing {p b ell D u : ℕ} {α β : ℤ}
    (large : 5*b < p) (hb : 17 ≤ b) (hL : p+1 = 2*ell) (prime : ell.Prime)
    (a_bound : |α| ≤ (b : ℤ)+1) (b_bound : |β| ≤ (b : ℤ)+1)
    (a_ne : α ≠ 0) (b_ne : β ≠ 0)
    (cross : |α| * ((p : ℤ)+1-β) = (D : ℤ)*(u : ℤ)^2) : ¬ell ∣ D := by
  intro d
  have ellZ : (b : ℤ)+1 < ell := by
    exact_mod_cast (show b+1 < ell by omega)
  have not_divides {x : ℤ} (nz : x ≠ 0) (bound : |x| ≤ (b : ℤ)+1) : ¬ (ell : ℤ) ∣ x := by
    intro hd
    have le := Int.le_of_dvd (abs_pos.mpr nz) ((dvd_abs _ _).mpr hd)
    omega
  have leftD : (ell : ℤ) ∣ |α| * ((p : ℤ)+1-β) := by
    rw [cross]
    exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr d) _
  have absD : ell ∣ (|α| * ((p : ℤ)+1-β)).natAbs := by
    exact Int.natAbs_dvd_natAbs.mpr leftD
  rw [Int.natAbs_mul] at absD
  rcases prime.dvd_mul.mp absD with bad | bad
  · have in_int : (ell : ℤ) ∣ |α| := Int.natAbs_dvd_natAbs.mp bad
    exact not_divides a_ne a_bound ((dvd_abs _ _).mp in_int)
  · have in_int : (ell : ℤ) ∣ (p : ℤ)+1-β := Int.natAbs_dvd_natAbs.mp bad
    have total : (ell : ℤ) ∣ (p : ℤ)+1 := by
      exact_mod_cast (show ell ∣ p+1 from ⟨2, by rw [hL]; ring⟩)
    exact not_divides b_ne b_bound
      (by simpa only [sub_sub_cancel] using Int.dvd_sub total in_int)

/-- The crossed odd squares are incompatible with either special terminal
shape. The squarefree condition on D is unnecessary for the obstruction. -/
theorem crossed_squares_obstructed {p b D u v : ℕ} {α β : ℤ}
    (large : 5*b < p) (hb : 17 ≤ b)
    (a_bound : |α| ≤ (b : ℤ)+1) (b_bound : |β| ≤ (b : ℤ)+1)
    (odd_a : Odd α) (odd_b : Odd β) (distinct : α ≠ β)
    (sign : (0 < α ∧ 0 < β) ∨ (α < 0 ∧ β < 0))
    (odd_D : Odd D) (odd_u : Odd u) (odd_v : Odd v)
    (left : |α| * ((p : ℤ)+1-β) = (D : ℤ)*(u : ℤ)^2)
    (right : |β| * ((p : ℤ)+1-α) = (D : ℤ)*(v : ℤ)^2)
    (shape : (∃ e : ℕ, p+1 = 2^e) ∨ (∃ ell : ℕ, ell.Prime ∧ Odd ell ∧ p+1 = 2*ell)) :
    False := by
  have largeZ : 5*(b : ℤ) < p := by exact_mod_cast large
  have bZ : (17 : ℤ) ≤ b := by exact_mod_cast hb
  have dOne : (1 : ℤ) ≤ D := by
    have h : 1 ≤ D := by have := Nat.odd_iff.mp odd_D; omega
    exact_mod_cast h
  have bound_square {a x : ℤ} {w : ℕ} (ra : |a| ≤ (b : ℤ)+1)
      (rx : |x| ≤ (b : ℤ)+1) (eq : |a| * ((p : ℤ)+1-x) = (D : ℤ)*(w : ℤ)^2) :
      (w : ℤ)^2 ≤ ((b : ℤ)+1)*((p : ℤ)+b+2) := by
    obtain ⟨low, high⟩ := abs_le.mp rx
    calc
      _ ≤ (D : ℤ)*(w : ℤ)^2 := le_mul_of_one_le_left (sq_nonneg _) dOne
      _ = _ := eq.symm
      _ ≤ _ := mul_le_mul ra (by omega) (by omega) (by omega)
  have sum_square : ((u : ℤ)+v)^2 ≤
      4*((b : ℤ)+1)*((p : ℤ)+b+2) := by
    nlinarith only [bound_square a_bound b_bound left, bound_square b_bound a_bound right,
      sq_nonneg ((u : ℤ)-v)]
  have small : u+v < p+1 := by
    by_contra! bad
    have badZ : (p : ℤ)+1 ≤ (u : ℤ)+v := by exact_mod_cast bad
    have sq := mul_le_mul badZ badZ (show (0 : ℤ) ≤ (p : ℤ)+1 by positivity)
      (show (0 : ℤ) ≤ (u : ℤ)+v by positivity)
    nlinarith only [sq, sum_square, terminal_square_bound large hb]
  have diff := crossed_difference (L := (p : ℤ)+1) sign
  rw [left, right, ← mul_sub] at diff
  have product_ne : ((p : ℤ)+1)*(α-β) ≠ 0 :=
    mul_ne_zero (by positivity) (sub_ne_zero.mpr distinct)
  have uv_ne : u ≠ v := by
    intro eq
    rw [eq, sub_self, mul_zero] at diff
    exact diff.elim (fun h => product_ne h.symm) (fun h => (neg_ne_zero.mpr product_ne) h.symm)
  have even_gap : (2 : ℤ) ∣ α-β := by
    obtain ⟨x, hx⟩ := odd_a
    obtain ⟨y, hy⟩ := odd_b
    exact ⟨x-y, by omega⟩
  obtain ⟨k, hk⟩ := even_gap
  have divisible : (↑(2*(p+1)) : ℤ) ∣ (D : ℤ)*((u : ℤ)^2-(v : ℤ)^2) := by
    rcases diff with h | h
    · refine ⟨k, ?_⟩
      rw [h, hk]
      push_cast
      ring
    · refine ⟨-k, ?_⟩
      rw [h, hk]
      push_cast
      ring
  have full_shape :
      (∃ e : ℕ, p+1 = 2^e) ∨ (∃ ell : ℕ, ell.Prime ∧ Odd ell ∧ p+1 = 2*ell ∧ ¬ell ∣ D) := by
    rcases shape with pow | ⟨ell, hp, ho, eq⟩
    · exact Or.inl pow
    · have a_ne : α ≠ 0 := by rcases sign with ⟨a,b⟩ | ⟨a,b⟩ <;> omega
      have b_ne : β ≠ 0 := by rcases sign with ⟨a,b⟩ | ⟨a,b⟩ <;> omega
      exact Or.inr ⟨ell, hp, ho, eq, prime_unit_in_crossing large hb eq hp a_bound b_bound a_ne b_ne left⟩
  rcases lt_or_gt_of_ne uv_ne with less | more
  · have reverse : (↑(2*(p+1)) : ℤ) ∣ (D : ℤ)*((v : ℤ)^2-(u : ℤ)^2) := by
      rw [show (D : ℤ)*((v : ℤ)^2-(u : ℤ)^2) = -((D : ℤ)*((u : ℤ)^2-(v : ℤ)^2)) by ring]
      exact Int.dvd_neg.mpr divisible
    exact no_ordered_crossings odd_D odd_v odd_u less (by omega) reverse full_shape
  · exact no_ordered_crossings odd_D odd_u odd_v more small divisible full_shape

private theorem common_odd_squares {A B : ℕ} (odd_A : Odd A) (odd_B : Odd B)
    {r : ℚ} (square_class : (A : ℚ) = r^2*(B : ℚ)) :
    ∃ D u v : ℕ, Odd D ∧ Odd u ∧ Odd v ∧ u.Coprime v ∧ A = D*u^2 ∧ B = D*v^2 := by
  let u := r.num.natAbs
  let v := r.den
  have v_pos : 0 < v := r.den_pos
  have v_cast_ne : (v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr v_pos.ne'
  have fraction : r = (r.num : ℚ) / (v : ℚ) := (Rat.num_div_den r).symm
  have crossQ : (A : ℚ)*(v : ℚ)^2 = (B : ℚ)*(r.num : ℚ)^2 := calc
    _ = ((r.num : ℚ)/(v : ℚ))^2*(B : ℚ)*(v : ℚ)^2 := by rw [← fraction, ← square_class]
    _ = _ := by field_simp [v_cast_ne]
  have crossZ : (A : ℤ)*(v : ℤ)^2 = (B : ℤ)*r.num^2 := by exact_mod_cast crossQ
  have cross : A*v^2 = B*u^2 := by
    simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, u] using congrArg Int.natAbs crossZ
  have A_pos : 0 < A := by have := Nat.odd_iff.mp odd_A; omega
  have nonzero : u ≠ 0 := by
    intro zero
    have pos := Nat.mul_pos A_pos (pow_pos v_pos 2)
    rw [zero] at cross
    simp only [zero_pow (by decide : 2 ≠ 0), mul_zero] at cross
    exact pos.ne' cross
  have coprime : u.Coprime v := r.reduced
  have divisor : u^2 ∣ v^2*A := ⟨B, by rw [mul_comm (v^2), cross, mul_comm]⟩
  obtain ⟨D, a_eq⟩ := (coprime.pow 2 2).dvd_of_dvd_mul_left divisor
  have a_form : A = D*u^2 := a_eq.trans (mul_comm _ _)
  have b_form : B = D*v^2 := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos (Nat.pos_of_ne_zero nonzero) 2)
    calc
      u^2*B = B*u^2 := mul_comm _ _
      _ = A*v^2 := cross.symm
      _ = u^2*(D*v^2) := by rw [a_eq, mul_assoc]
  have parity_a := Nat.odd_mul.mp (a_form ▸ odd_A)
  have parity_b := Nat.odd_mul.mp (b_form ▸ odd_B)
  exact ⟨D, u, v, parity_a.1, (Nat.odd_pow_iff (by decide : 2 ≠ 0)).mp parity_a.2,
    (Nat.odd_pow_iff (by decide : 2 ≠ 0)).mp parity_b.2, coprime, a_form, b_form⟩

private theorem square_forms_mod_four {A B D u v : ℕ} (odd_u : Odd u) (odd_v : Odd v)
    (a_eq : A = D*u^2) (b_eq : B = D*v^2) : (A : ℤ) ≡ (B : ℤ) [ZMOD 4] := by
  obtain ⟨x, xu⟩ := odd_u
  obtain ⟨y, yv⟩ := odd_v
  have ux : (u : ℤ) = 2*(x : ℤ)+1 := by exact_mod_cast xu
  have vy : (v : ℤ) = 2*(y : ℤ)+1 := by exact_mod_cast yv
  apply Int.modEq_iff_dvd.mpr
  refine ⟨(D : ℤ)*((y : ℤ)^2+y-(x : ℤ)^2-x), ?_⟩
  rw [a_eq, b_eq]
  push_cast
  rw [ux, vy]
  ring

private theorem signed_product_mod_four {L a : ℤ} (even_L : Even L) (odd_a : Odd a) :
    a*(L-a) ≡ L-1 [ZMOD 4] := by
  obtain ⟨k, hk⟩ := even_L
  obtain ⟨j, hj⟩ := odd_a
  have hL : L = 2*k := by omega
  apply Int.modEq_iff_dvd.mpr
  refine ⟨j*(j+1-k), ?_⟩
  rw [hL, hj]
  ring

private theorem same_sign_of_congruent_abs {L α β : ℤ} (even_L : Even L)
    (odd_a : Odd α) (odd_b : Odd β) (a_ne : α ≠ 0) (b_ne : β ≠ 0)
    (abs_eq : |α| * (L-α) ≡ |β| * (L-β) [ZMOD 4]) :
    (0 < α ∧ 0 < β) ∨ (α < 0 ∧ β < 0) := by
  have a_mod := signed_product_mod_four even_L odd_a
  have b_mod := signed_product_mod_four even_L odd_b
  have neg_impossible : ¬ (-(L-1) ≡ L-1 [ZMOD 4]) := by
    intro h
    obtain ⟨k, hk⟩ := even_L
    obtain ⟨d, hd⟩ := Int.modEq_iff_dvd.mp h
    omega
  rcases lt_or_gt_of_ne a_ne with a_neg | a_pos <;>
    rcases lt_or_gt_of_ne b_ne with b_neg | b_pos
  · exact Or.inr ⟨a_neg,b_neg⟩
  · rw [abs_of_neg a_neg, abs_of_pos b_pos, neg_mul] at abs_eq
    exact (neg_impossible (a_mod.neg.symm.trans (abs_eq.trans b_mod))).elim
  · rw [abs_of_pos a_pos, abs_of_neg b_neg, neg_mul] at abs_eq
    exact (neg_impossible ((a_mod.symm.trans (abs_eq.trans b_mod.neg)).symm)).elim
  · exact Or.inl ⟨a_pos,b_pos⟩

private theorem odd_product_to_nat {x m : ℤ} (odd_x : Odd x) (odd_m : Odd m) (pos : 0 < m) :
    let A := (|x| * m).toNat
    (A : ℤ) = |x| * m ∧ Odd A := by
  intro A
  have abs_odd : Odd |x| := by
    rcases le_or_gt 0 x with nonneg | neg
    · simpa only [abs_of_nonneg nonneg] using odd_x
    · simpa only [abs_of_neg neg] using odd_x.neg
  have cast : (A : ℤ) = |x| * m := Int.toNat_of_nonneg (mul_nonneg (abs_nonneg _) pos.le)
  refine ⟨cast, ?_⟩
  have odd_int : Odd (A : ℤ) := cast.symm ▸ Int.odd_mul.mpr ⟨abs_odd, odd_m⟩
  rw [Int.odd_iff] at odd_int
  exact Nat.odd_iff.mpr (by exact_mod_cast odd_int)

/-- The positive square classes differ for the two terminal shapes.
The centers may have either sign. -/
theorem positive_classes_obstructed {p b : ℕ} {α β : ℤ}
    (large : 5*b < p) (hb : 17 ≤ b) (odd_p : Odd p)
    (a_bound : |α| ≤ (b : ℤ)+1) (b_bound : |β| ≤ (b : ℤ)+1)
    (odd_a : Odd α) (odd_b : Odd β) (distinct : α ≠ β)
    (shape : (∃ e : ℕ, p+1 = 2^e) ∨ (∃ ell : ℕ, ell.Prime ∧ Odd ell ∧ p+1 = 2*ell)) :
    ¬ ∃ r : ℚ, ((|α| * ((p : ℤ)+1-α) : ℤ) : ℚ) =
      r^2 * ((|β| * ((p : ℤ)+1-β) : ℤ) : ℚ) := by
  rintro ⟨r, relation⟩
  let L : ℤ := (p : ℤ)+1
  let m := L-α
  let n := L-β
  have largeZ : 5*(b : ℤ) < p := by exact_mod_cast large
  have bZ : (17 : ℤ) ≤ b := by exact_mod_cast hb
  have m_pos : 0 < m := by have := (abs_le.mp a_bound).2; dsimp [m, L]; omega
  have n_pos : 0 < n := by have := (abs_le.mp b_bound).2; dsimp [n, L]; omega
  have even_L : Even L := by
    obtain ⟨k, hk⟩ := odd_p
    have cast : (p : ℤ) = 2*(k : ℤ)+1 := by exact_mod_cast hk
    exact ⟨(k : ℤ)+1, by dsimp [L]; omega⟩
  have odd_difference {x : ℤ} (odd_x : Odd x) : Odd (L-x) := by
    obtain ⟨j, hj⟩ := odd_x
    obtain ⟨k, hk⟩ := even_L
    exact ⟨k-j-1, by omega⟩
  have m_odd : Odd m := odd_difference odd_a
  have n_odd : Odd n := odd_difference odd_b
  let A := (|α| * m).toNat
  let B := (|β| * n).toNat
  have data_a : (A : ℤ) = |α| * m ∧ Odd A := odd_product_to_nat odd_a m_odd m_pos
  have data_b : (B : ℤ) = |β| * n ∧ Odd B := odd_product_to_nat odd_b n_odd n_pos
  change ((|α| * m : ℤ) : ℚ) = r^2 * ((|β| * n : ℤ) : ℚ) at relation
  have sq_relation : (A : ℚ) = r^2*(B : ℚ) := by
    have cast_a : (A : ℚ) = ((|α| * m : ℤ) : ℚ) := by exact_mod_cast data_a.1
    have cast_b : (B : ℚ) = ((|β| * n : ℤ) : ℚ) := by exact_mod_cast data_b.1
    rw [cast_a, cast_b]
    exact relation
  obtain ⟨d, x, y, _, x_odd, y_odd, _, a_eq, b_eq⟩ := common_odd_squares data_a.2 data_b.2 sq_relation
  have mod_four := square_forms_mod_four x_odd y_odd a_eq b_eq
  rw [data_a.1, data_b.1] at mod_four
  have a_ne : α ≠ 0 := by rintro rfl; exact Int.not_odd_zero odd_a
  have b_ne : β ≠ 0 := by rintro rfl; exact Int.not_odd_zero odd_b
  have sign := same_sign_of_congruent_abs even_L odd_a odd_b a_ne b_ne mod_four
  let C := (|α| * n).toNat
  let F := (|β| * m).toNat
  have cross_left : (C : ℤ) = |α| * n ∧ Odd C := odd_product_to_nat odd_a n_odd n_pos
  have cross_right : (F : ℤ) = |β| * m ∧ Odd F := odd_product_to_nat odd_b m_odd m_pos
  have m_ne : (m : ℚ) ≠ 0 := Int.cast_ne_zero.mpr m_pos.ne'
  have crossing : (C : ℚ) = (r*(n : ℚ)/(m : ℚ))^2*(F : ℚ) := by
    have cast_left : (C : ℚ) = ((|α| * n : ℤ) : ℚ) := by exact_mod_cast cross_left.1
    have cast_right : (F : ℚ) = ((|β| * m : ℤ) : ℚ) := by exact_mod_cast cross_right.1
    rw [cast_left, cast_right]
    push_cast at relation ⊢
    field_simp [m_ne]
    linear_combination relation
  obtain ⟨D, u, v, odd_D, odd_u, odd_v, _, c_eq, f_eq⟩ :=
    common_odd_squares cross_left.2 cross_right.2 crossing
  have c_cross : |α| * n = (D : ℤ)*(u : ℤ)^2 := by
    rw [← cross_left.1]
    exact_mod_cast c_eq
  have f_cross : |β| * m = (D : ℤ)*(v : ℤ)^2 := by
    rw [← cross_right.1]
    exact_mod_cast f_eq
  exact crossed_squares_obstructed large hb a_bound b_bound odd_a odd_b distinct sign
    odd_D odd_u odd_v c_cross f_cross shape

/-- The odd choice between the two signed indices i+1 and −i. -/
def signedIndex (i : ℕ) : ℤ := if i % 2 = 0 then (i : ℤ)+1 else -(i : ℤ)

private theorem signed_index_odd (i : ℕ) : Odd (signedIndex i) := by
  unfold signedIndex
  split_ifs with parity
  · exact ⟨(i/2 : ℕ), by omega⟩
  · exact ⟨-((i/2 : ℕ) : ℤ)-1, by omega⟩

private theorem signed_index_bound (i : ℕ) : |signedIndex i| ≤ (i : ℤ)+1 := by
  unfold signedIndex
  split_ifs
  · rw [abs_of_nonneg (by positivity)]
  · rw [abs_neg, abs_of_nonneg (by positivity)]
    omega

private theorem signed_index_ne_of_lt {t b : ℕ} (order : t < b) :
    signedIndex t ≠ signedIndex b := by
  unfold signedIndex
  split_ifs <;> omega

/-- At the two actual indices, the positive classes differ for either
terminal shape as soon as the geometric bounds hold. -/
theorem terminal_index_classes_distinct {p b t : ℕ} (prime : p.Prime)
    (large : 5*b < p) (hb : 17 ≤ b) (order : t < b)
    (shape : (∃ e : ℕ, p+1 = 2^e) ∨ (∃ ell : ℕ, ell.Prime ∧ Odd ell ∧ p+1 = 2*ell)) :
    ¬ ∃ r : ℚ, ((|signedIndex t| * ((p : ℤ)+1-signedIndex t) : ℤ) : ℚ) =
      r^2 * ((|signedIndex b| * ((p : ℤ)+1-signedIndex b) : ℤ) : ℚ) := by
  have orderZ : (t : ℤ) ≤ b := by exact_mod_cast order.le
  have odd_p := prime.odd_of_ne_two (show p ≠ 2 by omega)
  exact positive_classes_obstructed large hb odd_p
    ((signed_index_bound t).trans (by omega)) (signed_index_bound b)
    (signed_index_odd t) (signed_index_odd b) (signed_index_ne_of_lt order) shape

end OMA.S_mo_212985.SignedCenterClasses

#print axioms OMA.S_mo_212985.SignedCenterClasses.terminal_square_bound
#print axioms OMA.S_mo_212985.SignedCenterClasses.crossed_difference
#print axioms OMA.S_mo_212985.SignedCenterClasses.crossed_squares_obstructed
#print axioms OMA.S_mo_212985.SignedCenterClasses.positive_classes_obstructed
#print axioms OMA.S_mo_212985.SignedCenterClasses.terminal_index_classes_distinct
