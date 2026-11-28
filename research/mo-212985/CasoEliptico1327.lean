import Mathlib
import DescidaDosQuatroQuadrados

namespace OMA.S_mo_212985.FourSquareDescent

set_option maxHeartbeats 400000

/-- A rational with numerator and denominator odd in some integral presentation. -/
def OddRatio (x : ℚ) : Prop :=
  ∃ a b : ℤ, Odd a ∧ Odd b ∧ x = (a : ℚ) / (b : ℚ)

private theorem odd_ne_zero {a : ℤ} (ha : Odd a) : a ≠ 0 := by
  rintro rfl
  norm_num at ha

private theorem odd_cast_rat_ne_zero {a : ℤ} (ha : Odd a) : (a : ℚ) ≠ 0 :=
  Int.cast_ne_zero.mpr (odd_ne_zero ha)

theorem oddRatio_iff_reduced (x : ℚ) : OddRatio x ↔ Odd x.num ∧ Odd (x.den : ℤ) := by
  constructor
  · rintro ⟨a,b,ha,hb,h⟩
    rw [Rat.intCast_div_eq_divInt] at h
    obtain ⟨c,ac,bc⟩ := Rat.num_den_mk (odd_ne_zero hb) h
    exact ⟨(Int.odd_mul.mp (ac ▸ ha)).2, (Int.odd_mul.mp (bc ▸ hb)).2⟩
  · rintro ⟨ha,hb⟩
    exact ⟨x.num, x.den, ha, hb, by simpa using (Rat.num_div_den x).symm⟩

theorem oddRatio_iff_padicValRat_two (x : ℚ) (hx : x ≠ 0) :
    OddRatio x ↔ padicValRat 2 x = 0 := by
  have numne : x.num ≠ 0 := Rat.num_ne_zero.mpr hx
  rw [oddRatio_iff_reduced, padicValRat_def, sub_eq_zero]
  constructor
  · rintro ⟨hn,hd⟩
    have nodvd {a : ℤ} (hodd : Odd a) : ¬ (2 : ℤ) ∣ a := by
      obtain ⟨k,hk⟩ := hodd
      rintro ⟨q,hq⟩
      omega
    have hN : padicValInt 2 x.num = 0 := padicValInt.eq_zero_of_not_dvd (nodvd hn)
    have hD : padicValNat 2 x.den = 0 := padicValNat.eq_zero_of_not_dvd
      (fun h => nodvd hd (by exact_mod_cast h))
    rw [hN,hD]
  · intro he
    have eqv : padicValInt 2 x.num = padicValNat 2 x.den := by exact_mod_cast he
    have hN : padicValInt 2 x.num = 0 := by
      by_contra h
      have hn : (2 : ℤ) ∣ x.num := by
        by_contra ndvd
        exact h (padicValInt.eq_zero_of_not_dvd ndvd)
      have hd : (2 : ℕ) ∣ x.den := by
        by_contra ndvd
        exact h (eqv.trans (padicValNat.eq_zero_of_not_dvd ndvd))
      have divis := Nat.dvd_gcd (Int.natCast_dvd.mp (show (↑(2 : ℕ) : ℤ) ∣ x.num from hn)) hd
      rw [x.reduced.gcd_eq_one] at divis
      norm_num at divis
    have hD : padicValNat 2 x.den = 0 := eqv.symm.trans hN
    have hn : ¬ (2 : ℤ) ∣ x.num := by
      rcases padicValInt.eq_zero_iff.mp hN with h | h | h
      · norm_num at h
      · exact (numne h).elim
      · exact h
    have hd : ¬ (2 : ℤ) ∣ (x.den : ℤ) := by
      intro dvd
      have dn := Int.natCast_dvd_natCast.mp (show (↑(2 : ℕ) : ℤ) ∣ (x.den : ℤ) from dvd)
      rcases padicValNat.eq_zero_iff.mp hD with h | h | h
      · norm_num at h
      · exact x.den_nz h
      · exact h dn
    exact ⟨Int.not_even_iff_odd.mp (by rwa [even_iff_two_dvd]),
      Int.not_even_iff_odd.mp (by rwa [even_iff_two_dvd])⟩

private theorem OddRatio.ne_zero {x : ℚ} (hx : OddRatio x) : x ≠ 0 := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hx
  exact div_ne_zero (odd_cast_rat_ne_zero ha) (odd_cast_rat_ne_zero hb)

private theorem OddRatio.mul {x y : ℚ} (hx : OddRatio x) (hy : OddRatio y) :
    OddRatio (x*y) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hx
  obtain ⟨c, d, hc, hd, rfl⟩ := hy
  exact ⟨a*c, b*d, Int.odd_mul.mpr ⟨ha,hc⟩, Int.odd_mul.mpr ⟨hb,hd⟩, by
    push_cast
    rw [div_mul_div_comm]⟩

private theorem OddRatio.add_even {x : ℚ} (hx : OddRatio x) {n : ℤ} (hn : Even n) :
    OddRatio (x+(n : ℚ)) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := hx
  exact ⟨a+n*b,b,ha.add_even (hn.mul_right b),hb,by
    push_cast
    field_simp [odd_cast_rat_ne_zero hb]⟩

private theorem oddRatio_of_square {x : ℚ} (h : OddRatio (x^2)) : OddRatio x := by
  have h' := (oddRatio_iff_reduced _).mp h
  rw [Rat.num_pow, Rat.den_pow, Nat.cast_pow, pow_two, pow_two, Int.odd_mul,
    Int.odd_mul] at h'
  exact (oddRatio_iff_reduced x).mpr ⟨h'.1.1,h'.2.1⟩

private theorem odd_sq_mod_eight {a : ℤ} (ha : Odd a) : (a : ZMod 8)^2 = 1 := by
  obtain ⟨k, hk⟩ := ha
  have h : ∀ k : ZMod 8, (2*k+1)^2 = 1 := by decide
  rw [hk]
  push_cast
  exact h _

private theorem align_mod_four {a b c d : ℤ} (ha : Odd a) (hb : Odd b)
    (hc : Odd c) (hd : Odd d) :
    a*d ≡ c*b [ZMOD 4] ∨ a*d ≡ (-c)*b [ZMOD 4] := by
  have h₁ := Int.odd_mul.mpr ⟨ha,hd⟩
  have h₂ := Int.odd_mul.mpr ⟨hc,hb⟩
  obtain ⟨u, hu⟩ := h₁
  obtain ⟨v, hv⟩ := h₂
  unfold Int.ModEq
  rw [neg_mul, hu, hv]
  omega

private theorem aligned_pair {a b c d : ℤ} (ha : Odd a) (hb : Odd b)
    (hc : Odd c) (hd : Odd d) :
    ∃ c' : ℤ, Odd c' ∧ a*d ≡ c'*b [ZMOD 4] ∧
      (c' : ℚ)^2 = (c : ℚ)^2 := by
  rcases align_mod_four ha hb hc hd with h | h
  · exact ⟨c, hc, h, rfl⟩
  · exact ⟨-c, hc.neg, h, by simp⟩

private theorem align_remaining {a b c d e f : ℤ} (hb : Odd b)
    (h₁ : a*d ≡ c*b [ZMOD 4]) (h₂ : a*f ≡ e*b [ZMOD 4]) :
    c*f ≡ e*d [ZMOD 4] := by
  have h := (h₁.mul_right f).symm.trans (by
    simpa only [mul_assoc, mul_comm d f] using h₂.mul_right d)
  have h' : (c*f)*b ≡ (e*d)*b [ZMOD 4] := by
    convert h using 1 <;> ring
  have hbb : b*b ≡ 1 [ZMOD 4] := by
    obtain ⟨k, hk⟩ := hb
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-(k*k+k), ?_⟩
    rw [hk]
    ring
  have k₁ := h'.mul_right b
  have k₂ : (c*f)*1 ≡ (e*d)*(b*b) [ZMOD 4] := (hbb.mul_left (c*f)).symm.trans
    (by simpa only [mul_assoc] using k₁)
  simpa only [mul_one] using k₂.trans (hbb.mul_left (e*d))

private theorem curve_congruence {a b c d : ℤ} (ha : Odd a) (hb : Odd b)
    (hc : Odd c) (hd : Odd d)
    (curve : ((c : ℚ)/d)^2 =
      ((a : ℚ)/b) * ((a : ℚ)/b + 266772) * ((a : ℚ)/b + 318372)) :
    (a : ZMod 8) = (b : ZMod 8) := by
  have rational : (c : ℚ)^2 * (b : ℚ)^3 =
      (a : ℚ)*((a : ℚ)+266772*b)*((a : ℚ)+318372*b)*(d : ℚ)^2 := by
    field_simp [odd_cast_rat_ne_zero hb, odd_cast_rat_ne_zero hd] at curve
    linear_combination curve
  have integer : c^2*b^3 = a*(a+266772*b)*(a+318372*b)*d^2 := by
    exact_mod_cast rational
  have residue := congrArg (fun x : ℤ => (x : ZMod 8)) integer
  push_cast at residue
  have ha4 : Odd (a+266772*b) := ha.add_even (Even.mul_right (by decide) b)
  have same : ((a : ZMod 8)+266772*(b : ZMod 8)) =
      ((a : ZMod 8)+318372*(b : ZMod 8)) := by
    have h : (266772 : ZMod 8) = 318372 := by decide
    rw [h]
  have h4 : ((a : ZMod 8)+266772*(b : ZMod 8))^2 = 1 := by
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_ofNat] using odd_sq_mod_eight ha4
  rw [odd_sq_mod_eight hc, odd_sq_mod_eight hd, one_mul, mul_one, ← same] at residue
  rw [pow_succ, odd_sq_mod_eight hb, one_mul, mul_assoc, ← pow_two, h4, mul_one] at residue
  exact residue.symm

private theorem squarefree_dvd_of_square_product {d m g w : ℕ}
    (hd : Squarefree d) (hm : m ≠ 0) (hg : g ≠ 0)
    (square : w^2 = (m^2*d)*g) : d ∣ g := by
  rw [← Nat.prod_primeFactors_of_squarefree hd, Nat.prod_primeFactors_dvd_iff hg]
  intro p hp
  obtain ⟨hp', hpd, _⟩ := Nat.mem_primeFactors.mp hp
  apply Nat.mem_primeFactors.mpr
  refine ⟨hp', ?_, hg⟩
  by_contra hpg
  have equality := congrArg (fun n : ℕ => n.factorization p) square
  simp only [Nat.factorization_mul (mul_ne_zero (pow_ne_zero _ hm) hd.ne_zero) hg,
    Nat.factorization_mul (pow_ne_zero _ hm) hd.ne_zero, Nat.factorization_pow,
    Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul,
    Nat.factorization_eq_one_of_squarefree hd hp' hpd,
    Nat.factorization_eq_zero_of_not_dvd hpg] at equality
  omega

private theorem shifted_curve_squareclass {u v : ℚ} (upos : 0 < u) (vne : v ≠ 0)
    (curve : v^2 = u*(u^2-92493*u+1026749700)) :
    ∃ d : ℕ, Squarefree d ∧ d ∣ 1026749700 ∧
      ∃ r : ℚ, r ≠ 0 ∧ u = (d : ℚ)*r^2 := by
  let A := u.num.natAbs
  let B := u.den
  have Apos : 0 < A := by
    dsimp [A]
    have h := Rat.num_pos.mpr upos
    omega
  have Bpos : 0 < B := u.den_pos
  have Bq : (B : ℚ) ≠ 0 := by exact_mod_cast Bpos.ne'
  have reduced : A.Coprime B := u.reduced
  have ue : u = (A : ℚ) / (B : ℚ) := by
    have Anum : (A : ℤ) = u.num := Int.natAbs_of_nonneg (Rat.num_pos.mpr upos).le
    rw [← Rat.num_div_den u, ← Anum]
    push_cast
    rfl
  let G : ℤ := (A : ℤ)^2-92493*(A : ℤ)*(B : ℤ)+1026749700*(B : ℤ)^2
  have identity : (v*(B : ℚ)^2)^2 = (A : ℚ)*(B : ℚ)*(G : ℚ) := by
    rw [mul_pow, curve, ue]
    dsimp [G]
    push_cast
    field_simp [Bq]
  have Gne : G ≠ 0 := by
    intro hg
    rw [hg, Int.cast_zero, mul_zero] at identity
    exact pow_ne_zero _ (mul_ne_zero vne (pow_ne_zero _ Bq)) identity
  have square : IsSquare (((A : ℤ)*(B : ℤ)*G : ℤ) : ℚ) := by
    refine ⟨v*(B : ℚ)^2, ?_⟩
    push_cast
    simpa only [pow_two] using identity.symm
  obtain ⟨w, hw⟩ := Rat.isSquare_intCast_iff.mp square
  have eq_nat : w.natAbs^2 = A*B*G.natAbs := by
    have eq_abs := congrArg Int.natAbs hw
    simpa only [Int.natAbs_mul, Int.natAbs_natCast, pow_two] using eq_abs.symm
  obtain ⟨d,m,_,mpos,dm,dsf⟩ := Nat.sq_mul_squarefree_of_pos (Nat.mul_pos Apos Bpos)
  have dG : d ∣ G.natAbs := squarefree_dvd_of_square_product dsf mpos.ne'
    (by simpa using Gne) (by simpa only [dm] using eq_nat)
  have dAB : d ∣ A*B := ⟨m^2, by rw [← dm, mul_comm]⟩
  have dConstant : d ∣ (1026749700 : ℕ) := by
    rw [← Nat.prod_primeFactors_of_squarefree dsf,
      Nat.prod_primeFactors_dvd_iff (by decide : (1026749700 : ℕ) ≠ 0)]
    intro p hp
    obtain ⟨pprime,pd,_⟩ := Nat.mem_primeFactors.mp hp
    let _ : Fact p.Prime := ⟨pprime⟩
    have noCommon {ha : p ∣ A} {hb : p ∣ B} : False :=
      pprime.not_dvd_one (by
        have h := Nat.dvd_gcd ha hb
        rwa [reduced.gcd_eq_one] at h)
    have gzero : (G : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd G p).mpr (Int.natCast_dvd.mpr (pd.trans dG))
    dsimp [G] at gzero
    push_cast at gzero
    rcases (pprime.dvd_mul).mp (pd.trans dAB) with pa | pb
    · have az := (ZMod.natCast_eq_zero_iff A p).mpr pa
      have bn : (B : ZMod p) ≠ 0 :=
        fun z => noCommon (ha := pa) (hb := (ZMod.natCast_eq_zero_iff B p).mp z)
      rw [az] at gzero
      have value : (1026749700 : ZMod p)*(B : ZMod p)^2 = 0 := by
        simpa using gzero
      have c0 := (mul_eq_zero.mp value).resolve_right (pow_ne_zero _ bn)
      exact Nat.mem_primeFactors.mpr ⟨pprime, (ZMod.natCast_eq_zero_iff 1026749700 p).mp c0, by decide⟩
    · have bz := (ZMod.natCast_eq_zero_iff B p).mpr pb
      have an : (A : ZMod p) ≠ 0 :=
        fun z => noCommon (ha := (ZMod.natCast_eq_zero_iff A p).mp z) (hb := pb)
      rw [bz] at gzero
      exact False.elim (pow_ne_zero _ an (by simpa using gzero : (A : ZMod p)^2 = 0))
  refine ⟨d, dsf, dConstant, (m : ℚ)/(B : ℚ), div_ne_zero (by exact_mod_cast mpos.ne') Bq, ?_⟩
  have md : (m : ℚ)^2*(d : ℚ) = (A : ℚ)*(B : ℚ) := by exact_mod_cast dm
  rw [ue]
  field_simp [Bq]
  linear_combination -md

private theorem odd_sq_mod_four {a : ℤ} (ha : Odd a) : (a : ZMod 4)^2 = 1 := by
  obtain ⟨k, hk⟩ := ha
  have h : ∀ k : ZMod 4, (2*k+1)^2 = 1 := by decide
  rw [hk]
  push_cast
  exact h _

private theorem odd_one_mod_two {a : ℤ} (ha : Odd a) : (a : ZMod 2) = 1 := by
  obtain ⟨k, hk⟩ := ha
  rw [hk]
  push_cast
  have h : (2 : ZMod 2) = 0 := by decide
  rw [h, zero_mul, zero_add]

private theorem class_five_mod_eight {a b m n : ℤ} {d : ℕ}
    (ha : Odd a) (hb : Odd b) (h₈ : (a : ZMod 8) = (b : ZMod 8))
    (dsf : Squarefree d) (prim : m.natAbs.Coprime n.natAbs)
    (eqn : 4*b*(d : ℤ)*m^2 = (a+318372*b)*n^2) : (d : ZMod 8) = 5 := by
  have hn₀ : Odd (a+318372*b) := ha.add_even (Even.mul_right (by decide) b)
  have even_n : Even n := by
    by_contra not_even
    have no : Odd n := Int.not_even_iff_odd.mp not_even
    have ez := congrArg (fun x : ℤ => (x : ZMod 2)) eqn
    push_cast at ez
    have f : (4 : ZMod 2) = 0 := by decide
    have nz : (a : ZMod 2)+318372*(b : ZMod 2) = 1 := by
      simpa only [Int.cast_add, Int.cast_mul, Int.cast_ofNat] using odd_one_mod_two hn₀
    rw [f, nz, odd_one_mod_two no] at ez
    norm_num at ez
  have odd_m : Odd m := by
    by_contra no
    have me : Even m := Int.not_odd_iff_even.mp no
    obtain ⟨m', hm'⟩ := me
    obtain ⟨n', hn'⟩ := even_n
    have dm : (2 : ℤ) ∣ m := ⟨m', by omega⟩
    have dn : (2 : ℤ) ∣ n := ⟨n', by omega⟩
    have h := Nat.dvd_gcd (Int.natCast_dvd.mp (show (↑(2 : ℕ) : ℤ) ∣ m from dm))
      (Int.natCast_dvd.mp (show (↑(2 : ℕ) : ℤ) ∣ n from dn))
    rw [prim.gcd_eq_one] at h
    norm_num at h
  obtain ⟨k, hk⟩ := even_n
  have hn : n = 2*k := by omega
  rw [hn] at eqn
  have equal : b*(d : ℤ)*m^2 = (a+318372*b)*k^2 := by
    apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
    linear_combination eqn
  have odd_k : Odd k := by
    by_contra no
    have ke : Even k := Int.not_odd_iff_even.mp no
    obtain ⟨j, hj⟩ := ke
    have kj : (k : ZMod 4)^2 = 0 := by
      have four : (4 : ZMod 4) = 0 := by decide
      rw [hj]
      push_cast
      calc
        _ = 4*(j : ZMod 4)^2 := by ring
        _ = 0 := by rw [four, zero_mul]
    have ez := congrArg (fun x : ℤ => (x : ZMod 4)) equal
    push_cast at ez
    rw [odd_sq_mod_four odd_m, kj, mul_one, mul_zero] at ez
    have dz : (d : ZMod 4) = 0 := by
      calc
        (d : ZMod 4) = (b : ZMod 4)^2*(d : ZMod 4) := by
          rw [odd_sq_mod_four hb, one_mul]
        _ = 0 := by linear_combination (b : ZMod 4) * ez
    exact Nat.squarefree_iff_prime_squarefree.mp dsf 2 (by decide)
      ((ZMod.natCast_eq_zero_iff d 4).mp dz)
  have es := congrArg (fun x : ℤ => (x : ZMod 8)) equal
  push_cast at es
  have c : (318372 : ZMod 8) = 4 := by decide
  rw [odd_sq_mod_eight odd_m, odd_sq_mod_eight odd_k, mul_one, mul_one, h₈, c] at es
  calc
    (d : ZMod 8) = (b : ZMod 8)^2*(d : ZMod 8) := by
      rw [odd_sq_mod_eight hb, one_mul]
    _ = 5*(b : ZMod 8)^2 := by linear_combination (b : ZMod 8) * es
    _ = 5 := by rw [odd_sq_mod_eight hb, mul_one]

private theorem divisor_five {d : ℕ} (dsf : Squarefree d) (dvd : d ∣ 1026749700)
    (h : (d : ZMod 8) = 5) : 5 ∣ d := by
  by_contra no5
  have no2 : ¬ 2 ∣ d := by
    rintro ⟨x,rfl⟩
    have hn : ∀ x : ZMod 8, 2*x ≠ 5 := by decide
    exact hn (x : ZMod 8) (by simpa using h)
  have residues : ∀ i ∈ d.primeFactors,
      (i : ZMod 8) = 1 ∨ (i : ZMod 8) = 3 := by
    intro i hi
    obtain ⟨pi,di,_⟩ := Nat.mem_primeFactors.mp hi
    have factors : (1026749700 : ℕ).primeFactors = {2,3,5,43,617} := by decide +kernel
    have hi' : i ∈ (1026749700 : ℕ).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨pi, di.trans dvd, by decide⟩
    rw [factors] at hi'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi'
    rcases hi' with rfl | rfl | rfl | rfl | rfl
    · exact (no2 di).elim
    · exact Or.inr (by decide)
    · exact (no5 di).elim
    · exact Or.inr (by decide)
    · exact Or.inl (by decide)
  have closure : ∀ x y : ZMod 8, (x=1 ∨ x=3) → (y=1 ∨ y=3) →
      (x*y=1 ∨ x*y=3) := by decide
  have prod (s : Finset ℕ) (hs : ∀ i ∈ s, (i : ZMod 8) = 1 ∨ (i : ZMod 8) = 3) :
      (∏ i ∈ s, (i : ZMod 8)) = 1 ∨ (∏ i ∈ s, (i : ZMod 8)) = 3 := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact closure (i : ZMod 8) _ (hs i (Finset.mem_insert_self i s))
        (ih fun j hj => hs j (Finset.mem_insert_of_mem hj))
  have result := prod d.primeFactors residues
  rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree dsf, h] at result
  exact (by decide : ¬ ((5 : ZMod 8) = 1 ∨ (5 : ZMod 8) = 3)) result

private theorem no_shifted_curve_with_five {u v r : ℚ} {d : ℕ}
    (dsf : Squarefree d) (dc : d ∣ 1026749700) (d5 : 5 ∣ d) (rne : r ≠ 0)
    (urep : u = (d : ℚ)*r^2)
    (curve : v^2 = u*(u^2-92493*u+1026749700)) : False := by
  obtain ⟨k,hk⟩ := dc
  obtain ⟨c,hc⟩ := d5
  have cunit : ¬ 5 ∣ c := by
    rintro ⟨z,hz⟩
    exact Nat.squarefree_iff_prime_squarefree.mp dsf 5 (by decide)
      ⟨z, by rw [hc,hz]; ring⟩
  have cK : c*k = 205349940 := by
    rw [hc,mul_assoc] at hk
    omega
  have f : 5 ∣ c*k := by rw [cK]; decide
  have k5 : 5 ∣ k :=
    ((show Nat.Prime 5 by decide).dvd_mul.mp f).resolve_left cunit
  obtain ⟨e,he⟩ := k5
  have eunit : ¬ 5 ∣ e := by
    rintro ⟨z,hz⟩
    have hbad : (125 : ℕ) ∣ 1026749700 := ⟨c*z, by rw [hk,hc,he,hz]; ring⟩
    exact (by decide : ¬ (125 : ℕ) ∣ 1026749700) hbad
  let m := r.num
  let n := r.den
  have mne : (m : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (Rat.num_ne_zero.mpr rne)
  have nne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  have dne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr dsf.ne_zero
  have req : r = (m : ℚ)/(n : ℚ) := (Rat.num_div_den r).symm
  have ceq : (1026749700 : ℚ) = (d : ℚ)*(k : ℚ) := by exact_mod_cast hk
  let wRat := v*(n : ℚ)^3/((d : ℚ)*(m : ℚ))
  let Q : ℤ := (d : ℤ)*m^4-92493*m^2*(n : ℤ)^2+(k : ℤ)*(n : ℤ)^4
  have eQ : wRat^2 = (Q : ℚ) := by
    dsimp [wRat,Q]
    rw [div_pow,mul_pow,curve,urep,req]
    push_cast
    rw [ceq]
    field_simp [mne,nne,dne]
  have isSq : IsSquare (Q : ℚ) := ⟨wRat, by simpa only [pow_two] using eQ.symm⟩
  obtain ⟨w,hw⟩ := Rat.isSquare_intCast_iff.mp isSq
  have quartic : w^2 = (5*(c:ℤ))*m^4-92493*m^2*(n:ℤ)^2+(5*(e:ℤ))*(n:ℤ)^4 := by
    simpa only [Q,hc,he,Nat.cast_mul,Nat.cast_ofNat,pow_two] using hw.symm
  have primitive : ¬ ((5 : ℤ) ∣ m ∧ (5 : ℤ) ∣ (n : ℤ)) := by
    rintro ⟨hm,hn⟩
    have divis := Nat.dvd_gcd (Int.natCast_dvd.mp (show (↑(5 : ℕ) : ℤ) ∣ m from hm))
      (Int.natCast_dvd_natCast.mp (show (↑(5 : ℕ) : ℤ) ∣ (n : ℤ) from hn))
    have red : m.natAbs.Coprime n := r.reduced
    rw [red.gcd_eq_one] at divis
    norm_num at divis
  exact quartic_1327_at_five (by exact_mod_cast cunit) (by exact_mod_cast eunit)
    primitive quartic

/-- The cubic reached by half sums admits no point with odd numerator and denominator
in both coordinates. -/
theorem no_odd_cubic_1327 {x y : ℚ} (hx : OddRatio x) (hy : OddRatio y)
    (curve : y^2 = x*(x+266772)*(x+318372)) : False := by
  have yne := hy.ne_zero
  obtain ⟨a,b,ha,hb,xe⟩ := hx
  obtain ⟨c,d,hc,hd,ye⟩ := hy
  have a8 : (a : ZMod 8) = (b : ZMod 8) := by
    apply curve_congruence ha hb hc hd
    rwa [← xe, ← ye]
  let u := (x+318372)/4
  let v := y/8
  have vc : v^2 = u*(u^2-92493*u+1026749700) := by
    dsimp [u,v]
    linear_combination (1/64 : ℚ) * curve
  have vne : v ≠ 0 := div_ne_zero yne (by norm_num)
  have up : 0 < u := by
    by_contra! nonpos
    have term : 0 ≤ -92493*u := mul_nonneg_of_nonpos_of_nonpos (by norm_num) nonpos
    have pos : 0 < u^2-92493*u+1026749700 := by
      linarith only [sq_nonneg u,term]
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg nonpos pos.le))
      (vc ▸ sq_pos_of_ne_zero vne)
  obtain ⟨D,Dsf,Ddvd,r,rne,urep⟩ := shifted_curve_squareclass up vne vc
  have bn := odd_cast_rat_ne_zero hb
  have ue : u = ((a : ℚ)+318372*(b : ℚ))/(4*(b : ℚ)) := by
    dsimp [u]
    rw [xe]
    field_simp [bn]
  have ure : ((a : ℚ)+318372*(b : ℚ))/(4*(b : ℚ)) =
      (D : ℚ)*((r.num : ℚ)/(r.den : ℚ))^2 := by
    rw [← ue, Rat.num_div_den]
    exact urep
  have ide : 4*(b : ℤ)*(D : ℤ)*r.num^2 = (a+318372*b)*(r.den : ℤ)^2 := by
    have ideQ : 4*(b : ℚ)*(D : ℚ)*(r.num : ℚ)^2 =
        ((a : ℚ)+318372*(b : ℚ))*(r.den : ℚ)^2 := by
      field_simp [bn,Rat.den_ne_zero r] at ure
      linear_combination -ure
    exact_mod_cast ideQ
  have D8 : (D : ZMod 8) = 5 := class_five_mod_eight ha hb a8 Dsf
    (by simpa only [Int.natAbs_natCast] using r.reduced) ide
  exact no_shifted_curve_with_five Dsf Ddvd (divisor_five Dsf Ddvd D8) rne urep vc

/-- No point on the half-sum cubic has a 2-adic unit for its first coordinate. -/
theorem no_unit_x_cubic_1327 {x y : ℚ} (hx : OddRatio x)
    (curve : y^2 = x*(x+266772)*(x+318372)) : False := by
  have shiftA : OddRatio (x+266772) := hx.add_even (show Even (266772 : ℤ) by decide)
  have shiftB : OddRatio (x+318372) := hx.add_even (show Even (318372 : ℤ) by decide)
  have hy : OddRatio (y^2) := curve.symm ▸ (hx.mul shiftA).mul shiftB
  exact no_odd_cubic_1327 hx (oddRatio_of_square hy) curve

/-- Three rational unit roots cannot have these two differences of squares. -/
theorem no_odd_rational_square_shifts_1327 {r s t : ℚ}
    (hr : OddRatio r) (hs : OddRatio s) (ht : OddRatio t)
    (gap_s : s^2-r^2 = 1067088) (gap_t : t^2-r^2 = 1273488) : False := by
  obtain ⟨a,b,ha,hb,rfl⟩ := hr
  obtain ⟨c,d,hc,hd,rfl⟩ := hs
  obtain ⟨e,f,he,hf,rfl⟩ := ht
  obtain ⟨C,Codd,ac,Csq⟩ := aligned_pair ha hb hc hd
  obtain ⟨E,Eodd,ae,Esq⟩ := aligned_pair ha hb he hf
  have ce := align_remaining hb ac ae
  let R : ℚ := (a : ℚ)/b
  let S : ℚ := (C : ℚ)/d
  let T : ℚ := (E : ℚ)/f
  have rs : OddRatio (halfSum R S) := rational_half_sum_odd_of_mod_four ha hb hd ac
  have rt : OddRatio (halfSum R T) := rational_half_sum_odd_of_mod_four ha hb hf ae
  have st : OddRatio (halfSum S T) := rational_half_sum_odd_of_mod_four Codd hd hf ce
  have shift_s : quarterSquareDifference R S = 266772 := by
    dsimp [quarterSquareDifference,R,S]
    rw [div_pow, Csq, ← div_pow]
    linear_combination (1/4 : ℚ) * gap_s
  have shift_t : quarterSquareDifference R T = 318372 := by
    dsimp [quarterSquareDifference,R,T]
    rw [div_pow, Esq, ← div_pow]
    linear_combination (1/4 : ℚ) * gap_t
  have curve := (three_pair_sums R S T).2.2
  rw [shift_s,shift_t] at curve
  exact no_odd_cubic_1327 (rs.mul rt) ((rs.mul rt).mul st) curve.symm

theorem no_three_odd_rational_squares_1327 :
    ¬ ∃ z r s t : ℚ, OddRatio r ∧ OddRatio s ∧ OddRatio t ∧
      r^2 = z ∧ s^2 = z+1067088 ∧ t^2 = z+1273488 := by
  rintro ⟨z,r,s,t,hr,hs,ht,er,es,et⟩
  exact no_odd_rational_square_shifts_1327 hr hs ht
    (by rw [er,es]; ring) (by rw [er,et]; ring)

theorem no_three_two_adic_unit_squares_1327 :
    ¬ ∃ z r s t : ℚ, r ≠ 0 ∧ s ≠ 0 ∧ t ≠ 0 ∧
      padicValRat 2 r = 0 ∧ padicValRat 2 s = 0 ∧ padicValRat 2 t = 0 ∧
      r^2 = z ∧ s^2 = z+1067088 ∧ t^2 = z+1273488 := by
  rintro ⟨z,r,s,t,hr,hs,ht,vr,vs,vt,er,es,et⟩
  exact no_three_odd_rational_squares_1327
    ⟨z,r,s,t,(oddRatio_iff_padicValRat_two r hr).mpr vr,
      (oddRatio_iff_padicValRat_two s hs).mpr vs,(oddRatio_iff_padicValRat_two t ht).mpr vt,
      er,es,et⟩

end OMA.S_mo_212985.FourSquareDescent

#print axioms OMA.S_mo_212985.FourSquareDescent.no_three_odd_rational_squares_1327
#print axioms OMA.S_mo_212985.FourSquareDescent.no_unit_x_cubic_1327
#print axioms OMA.S_mo_212985.FourSquareDescent.no_three_two_adic_unit_squares_1327
