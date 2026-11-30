import Mathlib.Tactic
import Mathlib.NumberTheory.Multiplicity

namespace MO212985.DivisorQuartico

private theorem sum_upper {p X d e : ℤ} (hp : 0 < p) (hX : 0 < X) (small : X < p^2)
    (lower : p^2 ≤ 2*d) (upper : d ≤ p^2) (prod : d*e = p^4+4*X^2) :
    d+e < 7*p^2+4*X := by
  have p2pos : 0 < p^2 := pow_pos hp 2
  have p4pos : 0 < p^4 := pow_pos hp 4
  have X2pos : 0 < X^2 := pow_pos hX 2
  have dpos : 0 < d := by linarith only [lower, p2pos]
  have epos : 0 < e := by
    by_contra! nonpos
    have product_nonpos := mul_nonpos_of_nonneg_of_nonpos dpos.le nonpos
    nlinarith only [prod, product_nonpos, p4pos, X2pos]
  have productBound := mul_le_mul_of_nonneg_right lower epos.le
  have x_gap := mul_pos hX (sub_pos.mpr small)
  have p_gap := mul_pos p2pos (sub_pos.mpr small)
  have upper_e : p^2*e < p^2*(6*p^2+4*X) := by
    nlinarith only [prod, productBound, x_gap, p_gap]
  have sum_hi := lt_of_mul_lt_mul_left upper_e p2pos.le
  linarith only [sum_hi, upper]

private theorem square_mod_three (n : ℤ) : n^2 % 3 = if n % 3 = 0 then 0 else 1 := by
  have r : n%3 = 0 ∨ n%3 = 1 ∨ n%3 = 2 := by omega
  rw [pow_two, Int.mul_emod]
  rcases r with r | r | r <;> norm_num [r]

private theorem small_positive_index {p a b d X j : ℤ} (hp : 0 < p) (prime : Prime p)
    (odd : p % 2 = 1) (h_d : ¬ p ∣ d) (dpos : 0 < d) (top : j < 7)
    (total : a+b = p*j) (balance : 2*X*j+a*b = p^2) (norm : j*d = p^2+a^2) : j = 2 := by
  have positive_norm : 0 < j*d := by rw [norm]; positivity
  have jpos := pos_of_mul_pos_left positive_norm dpos.le
  have product_odd : (a*b)%2 = 1 := by
    have mod := congrArg (· % 2) balance
    have even_x : (2*X*j)%2 = 0 := by rw [mul_assoc]; omega
    have odd_p : p^2%2 = 1 := by rw [pow_two, Int.mul_emod, odd]; norm_num
    rw [Int.add_emod, even_x, odd_p] at mod
    simpa using mod
  rw [Int.mul_emod] at product_odd
  have ha : a%2 = 1 := by
    by_contra other
    have zero : a%2 = 0 := by omega
    simp [zero] at product_odd
  have hb : b%2 = 1 := by
    by_contra other
    have zero : b%2 = 0 := by omega
    simp [zero] at product_odd
  have even : j%2 = 0 := by
    have mod := congrArg (· % 2) total
    rw [Int.add_emod, ha, hb, Int.mul_emod, odd] at mod
    norm_num at mod
    omega
  have not_four : j ≠ 4 := by
    intro four
    have odd_p : Odd p := ⟨p/2, by omega⟩
    have odd_a : Odd a := ⟨a/2, by omega⟩
    rw [four] at norm
    have mod := congrArg (· % 4) norm
    have zero : (4*d)%4 = 0 := by omega
    rw [zero, Int.add_emod, Int.sq_mod_four_eq_one_of_odd odd_p,
      Int.sq_mod_four_eq_one_of_odd odd_a] at mod
    norm_num at mod
  have not_six : j ≠ 6 := by
    intro six
    rw [six] at norm
    have mod := congrArg (· % 3) norm
    have zero : (6*d)%3 = 0 := by omega
    rw [zero, Int.add_emod, square_mod_three, square_mod_three] at mod
    have p3 : p%3 = 0 := by
      by_contra other
      rw [if_neg other] at mod
      split at mod <;> norm_num at mod
    have a3 : a%3 = 0 := by
      by_contra other
      rw [if_pos p3, if_neg other] at mod
      norm_num at mod
    have prime_three : Prime (3 : ℤ) := by decide
    have div_p : (3 : ℤ) ∣ p := Int.dvd_iff_emod_eq_zero.mpr p3
    have div_three := prime_three.irreducible.dvd_symm prime.irreducible div_p
    have p_eq : p = 3 := le_antisymm (Int.le_of_dvd (by decide) div_three) (Int.le_of_dvd hp div_p)
    obtain ⟨k, ak⟩ := Int.dvd_iff_emod_eq_zero.mpr a3
    have div_nine : (9 : ℤ) ∣ 6*d := by
      refine ⟨1+k^2, ?_⟩
      rw [norm, p_eq, ak]
      ring
    have d9 := Int.dvd_iff_emod_eq_zero.mp div_nine
    apply h_d
    rw [p_eq]
    exact Int.dvd_iff_emod_eq_zero.mpr (by omega)
  omega

/-- For an odd prime and `0 < X < p^2` with `p ∤ X`, a divisor in the
indicated interval and residue class exists exactly when `X` is a square. -/
theorem square_iff_quartic_divisor_full_range {p X : ℤ} (hp : 0 < p) (prime : Prime p)
    (odd : p % 2 = 1) (hX : 0 < X) (small : X < p^2) (cop : ¬ p ∣ X) :
    (∃ x : ℤ, X = x^2) ↔ ∃ d : ℤ, d ∣ p^4+4*X^2 ∧ p^2 ≤ 2*d ∧ d ≤ p^2 ∧ p ∣ d-2*X := by
  constructor
  · rintro ⟨y, hy⟩
    let x := |y|
    have hx : X = x^2 := by dsimp [x]; rwa [sq_abs]
    have nonneg : 0 ≤ x := abs_nonneg y
    have short : x < p := by
      by_contra! large
      have first : 0 ≤ x-p := by omega
      have second : 0 ≤ x+p := by omega
      nlinarith only [mul_nonneg first second, hx, small]
    let d := p^2-2*p*x+2*X
    let e := p^2+2*p*x+2*X
    have prod : p^4+4*X^2 = d*e := by
      dsimp [d, e]
      linear_combination -4*p^2*hx
    refine ⟨d, ⟨e, prod⟩, ?_, ?_, ⟨p-2*x, ?_⟩⟩
    · dsimp [d]
      nlinarith only [sq_nonneg (p-2*x), hx]
    · have slope : 0 ≤ p-x := by omega
      dsimp [d]
      nlinarith only [mul_nonneg nonneg slope, hx]
    · dsimp [d]
      ring
  · rintro ⟨d, ⟨e, prod⟩, lower, upper, ⟨a, acong⟩⟩
    have product := prod.symm
    have p2pos : 0 < p^2 := pow_pos hp 2
    have not_two : ¬ p ∣ (2 : ℤ) := by
      intro h
      have top := Int.le_of_dvd (by decide : (0 : ℤ) < 2) h
      exact prime.ne_one (by omega)
    have not_twice := prime.not_dvd_mul not_two cop
    have ha : d = 2*X+p*a := by omega
    have e_cong : p ∣ e-2*X := by
      apply Or.resolve_left (prime.dvd_mul.mp ?_) not_twice
      refine ⟨p^3-a*e, ?_⟩
      linear_combination product - e*ha
    obtain ⟨b, bcong⟩ := e_cong
    have hb : e = 2*X+p*b := by omega
    have relation : p*((2*X)*(a+b)) = p*(p*(p^2-a*b)) := by
      rw [ha, hb] at product
      linear_combination product
    have cancel := mul_left_cancel₀ hp.ne' relation
    have ab_cong : p ∣ a+b := Or.resolve_left (prime.dvd_mul.mp ⟨p^2-a*b, cancel⟩) not_twice
    obtain ⟨j, jcong⟩ := ab_cong
    have total : d+e = 4*X+p^2*j := by
      linear_combination ha + hb + p*jcong
    have sum_hi := sum_upper hp hX small lower upper product
    have jhi : p^2*j < p^2*7 := by linarith only [total, sum_hi]
    have high_j := lt_of_mul_lt_mul_left jhi p2pos.le
    have balance_mul : p*(2*X*j+a*b) = p*p^2 := by
      rw [jcong] at cancel
      linear_combination cancel
    have balance := mul_left_cancel₀ hp.ne' balance_mul
    have norm : j*d = p^2+a^2 := by linear_combination j*ha + balance - a*jcong
    have h_d : ¬ p ∣ d := by
      rintro ⟨k, hk⟩
      exact not_twice ⟨k-a, by linear_combination hk - ha⟩
    have dpos : 0 < d := by linarith only [lower, p2pos]
    have jtwo := small_positive_index hp prime odd h_d dpos high_j jcong balance norm
    have sum_two : d+e = 2*p^2+4*X := by rw [jtwo] at total; linarith only [total]
    have discriminant : (d-p^2-2*X)^2 = p^2*(4*X) := by
      linear_combination d*sum_two - product
    have scaled : p^2*((a-p)^2) = p^2*(4*X) := by rw [ha] at discriminant; linear_combination discriminant
    have square := mul_left_cancel₀ p2pos.ne' scaled
    have even : (2 : ℤ) ∣ a-p := by
      apply Int.dvd_iff_emod_eq_zero.mpr
      by_contra odd_a
      have remainder : (a-p)%2 = 1 := by omega
      have square_mod := congrArg (· % 2) square
      have right_zero : (4*X)%2 = 0 := by omega
      rw [pow_two, Int.mul_emod, remainder, right_zero] at square_mod
      norm_num at square_mod
    obtain ⟨x, ax⟩ := even
    refine ⟨x, ?_⟩
    rw [ax] at square
    nlinarith only [square]

/-- The criterion under the narrower bound `4*X < p^2`. -/
theorem square_iff_quartic_divisor {p X : ℤ} (hp : 0 < p) (prime : Prime p)
    (odd : p % 2 = 1) (hX : 0 < X) (small : 4*X < p^2) (cop : ¬ p ∣ X) :
    (∃ x : ℤ, X = x^2) ↔ ∃ d : ℤ, d ∣ p^4+4*X^2 ∧ p^2 ≤ 2*d ∧ d ≤ p^2 ∧ p ∣ d-2*X :=
  square_iff_quartic_divisor_full_range hp prime odd hX (by linarith only [hX, small]) cop

#print axioms square_iff_quartic_divisor_full_range
#print axioms square_iff_quartic_divisor

end MO212985.DivisorQuartico
