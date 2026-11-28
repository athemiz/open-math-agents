import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OMA.S_mo_212985.IndividualCenterClass

private theorem mod_four_no_three_square : ∀ x : ZMod 4, x^2 ≠ 3 := by decide

/-- At a positive odd index, divisibility of the total by four suffices. -/
theorem positive_index_not_square {L a : ℕ} (four : 4 ∣ L) (odd_a : Odd a) (small : a ≤ L) :
    ¬ IsSquare (a*(L-a)) := by
  rintro square
  obtain ⟨w, eq⟩ := square.exists_sq
  have zL : (L : ZMod 4) = 0 := (ZMod.natCast_eq_zero_iff L 4).mpr four
  have za : (a : ZMod 4)^2 = 1 := by
    obtain ⟨k, hk⟩ := odd_a
    rw [hk]
    push_cast
    calc
      _ = (4 : ZMod 4)*((k : ZMod 4)^2+k)+1 := by ring
      _ = 1 := by rw [show (4 : ZMod 4) = 0 by decide, zero_mul, zero_add]
  have cast := congrArg (fun n : ℕ => (n : ZMod 4)) eq
  rw [Nat.cast_mul, Nat.cast_sub small, Nat.cast_pow, zL, zero_sub, mul_neg, ← pow_two, za] at cast
  exact mod_four_no_three_square (w : ZMod 4) (cast.symm.trans (by decide))

private theorem square_product_forms {a c : ℕ} (pos : 0 < a) (square : IsSquare (a*c)) :
    ∃ g u v : ℕ, 0 < g ∧ Squarefree g ∧ a = g*u^2 ∧ c = g*v^2 := by
  obtain ⟨g,u,gpos,upos,a_eq,squarefree_g⟩ := Nat.sq_mul_squarefree_of_pos pos
  obtain ⟨w,product_eq⟩ := square.exists_sq
  have dvd_sq : u^2 ∣ w^2 := ⟨g*c, by rw [← product_eq, ← a_eq, mul_assoc]⟩
  obtain ⟨z,w_eq⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp dvd_sq
  have gm_sq : g*c = z^2 := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos upos 2)
    calc
      u^2*(g*c) = a*c := by rw [← a_eq, mul_assoc]
      _ = w^2 := product_eq
      _ = u^2*z^2 := by rw [w_eq, mul_pow]
  obtain ⟨v,z_eq⟩ := (squarefree_g.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp ⟨c,gm_sq.symm⟩
  have c_eq : c = g*v^2 := by
    apply Nat.eq_of_mul_eq_mul_left gpos
    rw [gm_sq, z_eq]
    ring
  exact ⟨g,u,v,gpos,squarefree_g,a_eq.symm.trans (mul_comm _ _),c_eq⟩

private theorem power_below_sum {e u v : ℕ} (odd_u : Odd u) (odd_v : Odd v) (order : u < v)
    (dvd : 2^(e+1) ∣ (v-u)*(v+u)) : 2^e ≤ u+v := by
  obtain ⟨r,u_eq⟩ := odd_u
  obtain ⟨s,v_eq⟩ := odd_v
  have gap : v-u = 2*(s-r) := by omega
  have sum_eq : v+u = 2*(s+r+1) := by omega
  have parity : Odd (s-r) ∨ Odd (s+r+1) := by
    rw [Nat.odd_iff, Nat.odd_iff]
    omega
  rw [pow_succ'] at dvd
  rcases parity with odd_gap | odd_sum
  · rw [gap,mul_assoc] at dvd
    have half := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < (2 : ℕ)) dvd
    have hd := (odd_gap.coprime_two_right.pow_right e).symm.dvd_of_dvd_mul_left half
    have result := Nat.le_of_dvd (by omega : 0 < v+u) hd
    omega
  · rw [sum_eq,mul_comm (v-u),mul_assoc] at dvd
    have half := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < (2 : ℕ)) dvd
    have hd := (odd_sum.coprime_two_right.pow_right e).symm.dvd_of_dvd_mul_left half
    exact (Nat.le_of_dvd (Nat.sub_pos_of_lt order) hd).trans (by omega)

/-- A square at a negative odd index forces a bound on the terminal total
in terms of the residual factor and the absolute value of the signed index. -/
theorem negative_index_square_bound {L M e a : ℕ}
    (shape : L = 2^(e+1)*M) (positive : 0 < L) (odd_a : Odd a)
    (square : IsSquare (a*(L+a))) :
    ∃ g : ℕ, 0 < g ∧ Squarefree g ∧ g ∣ M ∧ g*L^2 < 8*M^2*(L+2*a) := by
  have a_pos : 0 < a := by have := Nat.odd_iff.mp odd_a; omega
  have even_L : Even L := (even_iff_two_dvd).mpr ⟨2^e*M, by rw [shape,pow_succ',mul_assoc]⟩
  have odd_other : Odd (L+a) := by
    obtain ⟨k,hk⟩ := even_L
    obtain ⟨r,hr⟩ := odd_a
    exact ⟨k+r, by omega⟩
  obtain ⟨g,u,v,g_pos,g_free,a_eq,c_eq⟩ := square_product_forms a_pos square
  have parity_left := Nat.odd_mul.mp (a_eq ▸ odd_a)
  have parity_right := Nat.odd_mul.mp (c_eq ▸ odd_other)
  have odd_u := (Nat.odd_pow_iff (by decide : 2 ≠ 0)).mp parity_left.2
  have odd_v := (Nat.odd_pow_iff (by decide : 2 ≠ 0)).mp parity_right.2
  have g_div_L : g ∣ L := by
    have left : g ∣ a := ⟨u^2,a_eq⟩
    have right : g ∣ L+a := ⟨v^2,c_eq⟩
    simpa using Nat.dvd_sub right left
  have g_div_M : g ∣ M := (parity_left.1.coprime_two_right.pow_right (e+1)).dvd_of_dvd_mul_left
    (shape ▸ g_div_L)
  have order : u < v := by
    by_contra! reverse
    have squares : v^2 ≤ u^2 := Nat.pow_le_pow_left reverse 2
    have mul_le := Nat.mul_le_mul_left g squares
    rw [← a_eq,← c_eq] at mul_le
    omega
  have aZ : (a : ℤ) = (g : ℤ)*(u : ℤ)^2 := by exact_mod_cast a_eq
  have cZ : (L : ℤ)+a = (g : ℤ)*(v : ℤ)^2 := by exact_mod_cast c_eq
  have relation : g*((v-u)*(v+u))=L := by
    exact_mod_cast (show (g : ℤ)*(↑(v-u)*(↑v+↑u)) = (L : ℤ) by
      rw [Nat.cast_sub order.le]
      nlinarith only [aZ,cZ])
  obtain ⟨k, M_eq⟩ := g_div_M
  have dvd : 2^(e+1) ∣ (v-u)*(v+u) := by
    refine ⟨k, Nat.eq_of_mul_eq_mul_left g_pos ?_⟩
    rw [relation,shape,M_eq]
    ring
  have p_sum := power_below_sum odd_u odd_v order dvd
  have uZ_lt_v : (u : ℤ) < v := by exact_mod_cast order
  have gZ : (0 : ℤ) < g := by exact_mod_cast g_pos
  have positive_gap := mul_pos gZ (sq_pos_of_pos (show 0 < (v : ℤ)-u by omega))
  have sum_bound : g*(u+v)^2 < 2*(L+2*a) := by
    exact_mod_cast (show (g : ℤ)*((u : ℤ)+v)^2 < 2*((L : ℤ)+2*a) by
      nlinarith only [aZ,cZ,positive_gap])
  have power_bound : g*(2^e)^2 < 2*(L+2*a) :=
    (Nat.mul_le_mul_left g (Nat.pow_le_pow_left p_sum 2)).trans_lt sum_bound
  have M_pos : 0 < M := by
    by_contra! zero
    have eq : M = 0 := by omega
    simp [eq] at shape
    omega
  refine ⟨g,g_pos,g_free,⟨k,M_eq⟩,?_⟩
  calc
    g*L^2 = (4*M^2)*(g*(2^e)^2) := by rw [shape,pow_succ']; ring
    _ < (4*M^2)*(2*(L+2*a)) := mul_lt_mul_of_pos_left power_bound (by positivity)
    _ = 8*M^2*(L+2*a) := by ring

/-- For a negative index, a terminal value at least sixteen times the
residual square excludes even the boundary case. -/
theorem negative_index_not_square {L M e a : ℕ}
    (shape : L = 2^(e+1)*M) (positive : 0 < L) (large : 16*M^2 ≤ L)
    (odd_a : Odd a) (size : 2*a ≤ L) : ¬ IsSquare (a*(L+a)) := by
  intro square
  obtain ⟨g,g_pos,_,_,bound⟩ := negative_index_square_bound shape positive odd_a square
  have upper : 8*M^2*(L+2*a) ≤ g*L^2 := calc
    _ ≤ 8*M^2*(2*L) := Nat.mul_le_mul_left (8*M^2) (by omega)
    _ = (16*M^2)*L := by ring
    _ ≤ L^2 := by simpa only [pow_two] using Nat.mul_le_mul_right L large
    _ ≤ g*L^2 := le_mul_of_one_le_left (by positivity) g_pos
  exact (not_lt_of_ge upper) bound

private theorem negative_complement_to_nat (L a : ℕ) :
    ((L : ℤ)-(-(a : ℤ))).toNat = L+a := by
  have cast : (L : ℤ)-(-(a : ℤ)) = ((L+a : ℕ) : ℤ) := by
    push_cast
    ring
  exact (congrArg Int.toNat cast).trans (Int.toNat_natCast (L+a))

/-- An individual signed center has nontrivial square class whenever the
absolute index is at most half the terminal value and the size bound holds. -/
theorem signed_index_not_square {L M : ℕ} {a : ℤ}
    (shape : ∃ j : ℕ, L = 2^j*M) (positive : 0 < L) (large : 16*M^2 ≤ L)
    (odd_a : Odd a) (size : 2*a.natAbs ≤ L) :
    ¬ IsSquare (a.natAbs*((L : ℤ)-a).toNat) := by
  obtain ⟨j,L_eq⟩ := shape
  have M_pos : 0 < M := by
    by_contra! zero
    have eq : M = 0 := by omega
    simp [eq] at L_eq
    omega
  have j_big : 2 ≤ j := by
    have msq : M ≤ M^2 := calc
      M = M*1 := (mul_one _).symm
      _ ≤ M*M := Nat.mul_le_mul_left M (show 1 ≤ M by omega)
      _ = M^2 := (pow_two _).symm
    by_contra! small
    have cases : j=0 ∨ j=1 := by omega
    rcases cases with eq | eq
    · simp [eq] at L_eq; omega
    · simp [eq] at L_eq; omega
  have abs_odd : Odd |a| := by
    rcases le_or_gt 0 a with pos | neg
    · simpa only [abs_of_nonneg pos] using odd_a
    · simpa only [abs_of_neg neg] using odd_a.neg
  have nat_odd : Odd a.natAbs := by
    rw [Int.abs_eq_natAbs,Int.odd_iff] at abs_odd
    exact Nat.odd_iff.mpr (by exact_mod_cast abs_odd)
  rcases le_or_gt 0 a with pos | neg
  · have a_eq : (a.natAbs : ℤ) = a := by rw [← Int.abs_eq_natAbs,abs_of_nonneg pos]
    have le : a.natAbs ≤ L := by omega
    have diff : ((L : ℤ)-a).toNat = L-a.natAbs := calc
      _ = ((L : ℤ)-(a.natAbs : ℤ)).toNat :=
        congrArg (fun x : ℤ => ((L : ℤ)-x).toNat) a_eq.symm
      _ = _ := by rw [← Nat.cast_sub le]; simp
    rw [diff]
    have four : 4 ∣ L := by
      rw [L_eq]
      exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 j_big) M
    exact positive_index_not_square four nat_odd le
  · have a_eq : a = -(a.natAbs : ℤ) := by
      rw [← Int.abs_eq_natAbs,abs_of_neg neg,neg_neg]
    have sum_eq : ((L : ℤ)-a).toNat = L+a.natAbs := calc
      _ = ((L : ℤ)-(-(a.natAbs : ℤ))).toNat :=
        congrArg (fun x : ℤ => ((L : ℤ)-x).toNat) a_eq
      _ = _ := negative_complement_to_nat L a.natAbs
    rw [sum_eq]
    have exp_eq : (j-1)+1 = j := by omega
    exact negative_index_not_square (e := j-1) (by rwa [exp_eq]) positive large nat_odd size

private theorem nat_square_of_rat_square {n : ℕ} (square : IsSquare (n : ℚ)) : IsSquare n := by
  obtain ⟨r,eq⟩ := square.exists_sq
  have den_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_ne_zero
  have crossQ : (n : ℚ)*(r.den : ℚ)^2 = (r.num : ℚ)^2 := calc
    _ = ((r.num : ℚ)/(r.den : ℚ))^2*(r.den : ℚ)^2 := by rw [Rat.num_div_den r,← eq]
    _ = _ := by field_simp [den_ne]
  have crossZ : (n : ℤ)*(r.den : ℤ)^2 = r.num^2 := by exact_mod_cast crossQ
  have cross : n*r.den^2 = r.num.natAbs^2 := by
    simpa only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] using congrArg Int.natAbs crossZ
  have den_divides : r.den ∣ r.num.natAbs := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    ⟨n,by rw [← cross,mul_comm]⟩
  have den_one : r.den = 1 :=
    Nat.eq_one_of_dvd_one (r.reduced.gcd_eq_one ▸ Nat.dvd_gcd den_divides (dvd_refl _))
  exact (isSquare_iff_exists_sq n).mpr ⟨r.num.natAbs, by simpa [den_one] using cross⟩

/-- The same obstruction holds for square classes over the rationals. -/
theorem signed_index_nontrivial_class {L M : ℕ} {a : ℤ}
    (shape : ∃ j : ℕ, L = 2^j*M) (positive : 0 < L) (large : 16*M^2 ≤ L)
    (odd_a : Odd a) (size : 2*a.natAbs ≤ L) :
    ¬ IsSquare ((a.natAbs*((L : ℤ)-a).toNat : ℕ) : ℚ) :=
  fun square => signed_index_not_square shape positive large odd_a size (nat_square_of_rat_square square)

/-- With p>5b, the bound on the absolute signed index implies the required
half bound. No primality hypothesis on p is needed. -/
theorem terminal_center_nontrivial_class {p b M : ℕ} {a : ℤ}
    (shape : ∃ j : ℕ, p+1 = 2^j*M) (large : 16*M^2 ≤ p+1) (gap : 5*b < p)
    (odd_a : Odd a) (size : a.natAbs ≤ b+1) :
    ¬ IsSquare ((a.natAbs*((p : ℤ)+1-a).toNat : ℕ) : ℚ) :=
  signed_index_nontrivial_class (L := p+1) (M := M) (a := a)
    shape (Nat.succ_pos p) large odd_a (by omega)

end OMA.S_mo_212985.IndividualCenterClass

#print axioms OMA.S_mo_212985.IndividualCenterClass.positive_index_not_square
#print axioms OMA.S_mo_212985.IndividualCenterClass.negative_index_square_bound
#print axioms OMA.S_mo_212985.IndividualCenterClass.signed_index_not_square
#print axioms OMA.S_mo_212985.IndividualCenterClass.terminal_center_nontrivial_class
