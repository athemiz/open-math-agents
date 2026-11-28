import Mathlib
import CasoEliptico1327
import ObstrucaoDoPrimo967

namespace OMA.S_mo_212985.Prime967

open OMA.S_mo_212985.FourSquareDescent

set_option maxHeartbeats 400000

private theorem den_add_int (x : ℚ) (a : ℤ) : (x+(a : ℚ)).den = x.den := by
  apply Nat.dvd_antisymm
  · simpa only [Rat.den_intCast,mul_one] using Rat.add_den_dvd x (a : ℚ)
  · have h : (x+(a : ℚ))+((-a : ℤ) : ℚ) = x := by push_cast; ring
    simpa only [h, Rat.den_intCast, mul_one] using
      Rat.add_den_dvd (x+(a : ℚ)) ((-a : ℤ) : ℚ)

private theorem same_root_den {r s : ℚ} {a : ℤ}
    (eq : s^2 = r^2+(a : ℚ)) : s.den = r.den := by
  apply Nat.pow_left_injective (show 2 ≠ 0 by decide)
  simpa only [Rat.den_pow, den_add_int] using congrArg Rat.den eq

private theorem signed_num (D a : ℤ) (Dodd : Odd D) (aodd : Odd a) :
    ∃ n k : ℤ, n = D+4*k ∧ n^2 = a^2 ∧ n.natAbs = a.natAbs := by
  have parity : (∃ k : ℤ, a = D+4*k) ∨ (∃ k : ℤ, -a = D+4*k) := by
    obtain ⟨j,hj⟩ := Dodd
    obtain ⟨i,hi⟩ := aodd
    by_cases h : (a-D) % 4 = 0
    · exact Or.inl ⟨(a-D)/4, by omega⟩
    · exact Or.inr ⟨(-a-D)/4, by omega⟩
  rcases parity with ⟨k,h⟩ | ⟨k,h⟩
  · exact ⟨a,k,h,rfl,rfl⟩
  · exact ⟨-a,k,h,by simp,by simp⟩

private theorem nums_square_difference {r s : ℚ} {a : ℤ}
    (den : s.den = r.den) (eq : s^2 = r^2+(a : ℚ)) :
    s.num^2-r.num^2 = a*(r.den : ℤ)^2 := by
  have hq : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  have hsr : (s.num : ℚ)/(r.den : ℚ) = s := by rw [← den,Rat.num_div_den]
  have smul := (div_eq_iff hq).mp hsr
  have rmul := (div_eq_iff hq).mp (Rat.num_div_den r)
  have h : (s.num : ℚ)^2-(r.num : ℚ)^2 = (a : ℚ)*(r.den : ℚ)^2 := by
    rw [smul,rmul,mul_pow,mul_pow,eq]
    ring
  exact_mod_cast h

private theorem odd_sq_mod_eight {n : ℤ} (h : Odd n) : (n : ZMod 8)^2=1 := by
  obtain ⟨k,hk⟩ := h
  have all : ∀ k : ZMod 8, (2*k+1)^2=1 := by decide
  rw [hk]
  push_cast
  exact all _

private theorem root_half_diff_mod_eight {D a b ka kb A h : ℤ}
    (Dodd : Odd D) (ha : a=D+4*ka) (hb : b=D+4*kb)
    (diff : b^2-a^2=4*A*D^2) (half : b-a=2*h) :
    (h : ZMod 8) = -(A : ZMod 8)*(D : ZMod 8) := by
  have a32 : 32 ∣ a^2+2*D*a-3*D^2 := by
    rw [ha]
    exact numerator_congruence D ka Dodd
  have b32 : 32 ∣ b^2+2*D*b-3*D^2 := by
    rw [hb]
    exact numerator_congruence D kb Dodd
  have bridge : (b^2+2*D*b-3*D^2)-(a^2+2*D*a-3*D^2) = 4*(D*(A*D+h)) := by
    linear_combination diff+2*D*half
  have dv := Int.dvd_sub b32 a32
  rw [bridge] at dv
  obtain ⟨k,hk⟩ := dv
  have small : 8 ∣ D*(A*D+h) := ⟨k,by omega⟩
  have mz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr small
  push_cast at mz
  have hd := odd_sq_mod_eight Dodd
  have key : (A : ZMod 8)*(D : ZMod 8)+(h : ZMod 8)=0 := by
    calc
      _ = (D : ZMod 8)^2*((A : ZMod 8)*(D : ZMod 8)+(h : ZMod 8)) := by rw [hd,one_mul]
      _ = 0 := by linear_combination (D : ZMod 8)*mz
  linear_combination key

private theorem squarefree_half_support {D h k G n : ℤ} {d m : ℕ}
    (Dne : D ≠ 0) (kne : k ≠ 0) (Gne : G ≠ 0) (mne : m ≠ 0)
    (sf : Squarefree d) (squarepart : m^2*d = h.natAbs)
    (prod : h*k=D^2*G) (sum : h+k=n) (prim : D.natAbs.Coprime n.natAbs) :
    d ∣ G.natAbs := by
  have hnG : G.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr Gne
  have hnD : D.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr Dne
  have hnk : k.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr kne
  have identity : (m^2*d)*k.natAbs = D.natAbs^2*G.natAbs := by
    rw [squarepart]
    simpa only [Int.natAbs_mul,Int.natAbs_pow] using congrArg Int.natAbs prod
  rw [← Nat.prod_primeFactors_of_squarefree sf, Nat.prod_primeFactors_dvd_iff hnG]
  intro q hq
  obtain ⟨pq,qd,_⟩ := Nat.mem_primeFactors.mp hq
  apply Nat.mem_primeFactors.mpr
  refine ⟨pq,?_,hnG⟩
  by_contra Gnot
  have qh : q ∣ h.natAbs := by rw [← squarepart]; exact dvd_mul_of_dvd_right qd _
  have qD : q ∣ D.natAbs := by
    have dprod : q ∣ D.natAbs^2*G.natAbs := by
      rw [← identity,squarepart]
      exact dvd_mul_of_dvd_left qh _
    exact pq.dvd_of_dvd_pow (pq.dvd_mul.mp dprod |>.resolve_right Gnot)
  have qknot : ¬ q ∣ k.natAbs := by
    intro qk
    have qn : q ∣ n.natAbs := by
      apply Int.natCast_dvd.mp
      rw [← sum]
      exact dvd_add (Int.natCast_dvd.mpr qh) (Int.natCast_dvd.mpr qk)
    have bad := Nat.dvd_gcd qD qn
    rw [prim.gcd_eq_one] at bad
    exact pq.not_dvd_one bad
  have eqf := congrArg (fun n : ℕ => n.factorization q) identity
  simp only [Nat.factorization_mul (mul_ne_zero (pow_ne_zero _ mne) sf.ne_zero) hnk,
    Nat.factorization_mul (pow_ne_zero _ mne) sf.ne_zero,
    Nat.factorization_mul (pow_ne_zero _ hnD) hnG, Nat.factorization_pow,
    Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul,
    Nat.factorization_eq_one_of_squarefree sf pq qd,
    Nat.factorization_eq_zero_of_not_dvd Gnot,
    Nat.factorization_eq_zero_of_not_dvd qknot] at eqf
  omega

private theorem signed_half_class {D h k G n σ : ℤ}
    (Dne : D ≠ 0) (Gpos : 0 < G) (hodd : Odd h)
    (prod : h*k=D^2*G) (sum : h+k=n) (prim : D.natAbs.Coprime n.natAbs)
    (sign : σ = if 0 < n then 1 else -1) :
    ∃ d m : ℕ, Squarefree d ∧ d ∣ G.natAbs ∧
      Odd (d : ℤ) ∧ Odd (m : ℤ) ∧ h = σ*(d : ℤ)*(m : ℤ)^2 := by
  have hprod : 0 < h*k := by rw [prod]; exact mul_pos (sq_pos_of_ne_zero Dne) Gpos
  have kne : k ≠ 0 := by
    rintro rfl
    norm_num at hprod
  have hne : h ≠ 0 := by
    rintro rfl
    norm_num at hprod
  have hp : 0 < h.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hne)
  obtain ⟨d,m,_,hm,sq,sf⟩ := Nat.sq_mul_squarefree_of_pos hp
  have support := squarefree_half_support Dne kne Gpos.ne' hm.ne' sf sq prod sum prim
  have im : (m : ℤ)^2*(d : ℤ) = (h.natAbs : ℤ) := by exact_mod_cast sq
  have σh : (h.natAbs : ℤ) = σ*h := by
    rcases mul_pos_iff.mp hprod with ⟨hp,kp⟩ | ⟨hp,kp⟩
    · have np : 0 < n := by omega
      rw [sign,if_pos np,one_mul]
      exact Int.natAbs_of_nonneg hp.le
    · have np : ¬ 0 < n := by omega
      rw [sign,if_neg np,neg_one_mul,← Int.natAbs_neg h]
      exact Int.natAbs_of_nonneg (by omega)
  have sig : σ^2 = 1 := by rw [sign]; split_ifs <;> norm_num
  have repr : h = σ*(d : ℤ)*(m : ℤ)^2 := by
    calc
      h = σ^2*h := by rw [sig,one_mul]
      _ = σ*(d : ℤ)*(m : ℤ)^2 := by
        rw [pow_two,mul_assoc,← σh,← im]
        ring
  have ho := repr ▸ hodd
  obtain ⟨sd,msq⟩ := Int.odd_mul.mp ho
  rw [pow_two] at msq
  exact ⟨d,m,sf,support,(Int.odd_mul.mp sd).2,(Int.odd_mul.mp msq).1,repr⟩

private theorem signed_class_mod_eight {h σ : ℤ} {d m : ℕ}
    (sig : σ^2=1) (mo : Odd (m : ℤ)) (repr : h=σ*(d : ℤ)*(m : ℤ)^2) :
    (d : ZMod 8) = (σ : ZMod 8)*(h : ZMod 8) := by
  have sigz := congrArg (fun z : ℤ => (z : ZMod 8)) sig
  push_cast at sigz
  have hz := congrArg (fun z : ℤ => (z : ZMod 8)) repr
  push_cast at hz
  have sq : (m : ZMod 8)^2 = 1 := by
    simpa only [Int.cast_natCast] using odd_sq_mod_eight mo
  rw [sq,mul_one] at hz
  calc
    (d : ZMod 8) = (σ : ZMod 8)^2*(d : ZMod 8) := by rw [sigz,one_mul]
    _ = (σ : ZMod 8)*(h : ZMod 8) := by linear_combination -(σ : ZMod 8)*hz

local instance : Fact (Nat.Prime 23) := ⟨by decide⟩

private theorem no_common_zero23 {a b : ℤ} (prim : a.natAbs.Coprime b.natAbs) :
    ¬((a : ZMod 23)=0 ∧ (b : ZMod 23)=0) := by
  rintro ⟨az,bz⟩
  have aa := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd a 23).mp az)
  have bb := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd b 23).mp bz)
  have inad := Nat.dvd_gcd aa bb
  rw [prim.gcd_eq_one] at inad
  norm_num at inad

private theorem square_mod23_of_rational_ratio {a b : ℤ} {r : ℚ}
    (unit_b : (b : ZMod 23) ≠ 0) (sqB : IsSquare (b : ZMod 23))
    (equation : (a : ℚ)=(b : ℚ)*r^2) : IsSquare (a : ZMod 23) := by
  have h := equation
  rw [← Rat.num_div_den r,div_pow] at h
  have qne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  field_simp [qne] at h
  have eq_int : a*(r.den : ℤ)^2 = b*r.num^2 := by exact_mod_cast h
  have modq := congrArg (fun z : ℤ => (z : ZMod 23)) eq_int
  push_cast at modq
  have modne : (r.den : ZMod 23) ≠ 0 := by
    intro hz
    rw [hz] at modq
    have bad : (b : ZMod 23)*(r.num : ZMod 23)^2=0 := by simpa using modq.symm
    have rz : (r.num : ZMod 23) = 0 := by
      simpa only [pow_two,mul_eq_zero,or_self] using (mul_eq_zero.mp bad).resolve_left unit_b
    have rc : r.num.natAbs.Coprime (r.den : ℤ).natAbs := by simpa using r.reduced
    exact no_common_zero23 rc ⟨rz,by simpa only [Int.cast_natCast] using hz⟩
  have reduce : (a : ZMod 23)=(b : ZMod 23)*((r.num : ZMod 23)/(r.den : ZMod 23))^2 := by
    field_simp [modne]
    linear_combination modq
  rw [reduce]
  exact sqB.mul ⟨_,pow_two _⟩

private theorem square_class_when_den_zero {D h k n G σ : ℤ} {d m : ℕ}
    (Dz : (D : ZMod 23)=0)
    (Gmod : (G : ZMod 23)=2)
    (sig : σ^2=1) (mne : m≠0)
    (hk : h*k=D^2*G) (summ : h+k=n)
    (hr : h=σ*(d : ℤ)*(m : ℤ)^2) :
    IsSquare ((d : ZMod 23)*((σ : ZMod 23)*(n : ZMod 23))) := by
  have rz := congrArg (fun z : ℤ => (z : ZMod 23)) hr
  have sigz := congrArg (fun z : ℤ => (z : ZMod 23)) sig
  have sz := congrArg (fun z : ℤ => (z : ZMod 23)) summ
  have pz := congrArg (fun z : ℤ => (z : ZMod 23)) hk
  push_cast at rz sigz sz pz
  have hkp : (h : ZMod 23)*(k : ZMod 23)=0 := by
    rw [Dz] at pz
    simpa using pz
  rcases mul_eq_zero.mp hkp with hz | kz
  · have kn : (k : ZMod 23)=(n : ZMod 23) := by simpa only [hz,zero_add] using sz
    have mn : (m : ℚ)≠0 := Nat.cast_ne_zero.mpr mne
    have hq : (h : ℚ)*(k : ℚ)=(D : ℚ)^2*(G : ℚ) := by exact_mod_cast hk
    have rq : (h : ℚ)=(σ : ℚ)*(d : ℚ)*(m : ℚ)^2 := by exact_mod_cast hr
    rw [rq] at hq
    have rat_eq : (((d : ℤ)*(σ*k) : ℤ) : ℚ)=(G : ℚ)*((D : ℚ)/(m : ℚ))^2 := by
      push_cast
      field_simp [mn]
      linear_combination hq
    have mG : (G : ZMod 23)≠0 := by rw [Gmod]; decide
    have sG : IsSquare (G : ZMod 23) := ⟨5, by rw [Gmod]; decide⟩
    have sres := square_mod23_of_rational_ratio mG sG rat_eq
    simpa only [Int.cast_mul,Int.cast_natCast,kn] using sres
  · have hn : (h : ZMod 23)=(n : ZMod 23) := by simpa only [kz,add_zero] using sz
    rw [← hn,rz]
    refine ⟨(d : ZMod 23)*(m : ZMod 23),?_⟩
    linear_combination ((d : ZMod 23)*(m : ZMod 23))^2 * sigz

private theorem square_cancel23 {x y : ZMod 23} (hy : y ≠ 0)
    (h : IsSquare (x*(y*y))) : IsSquare x := by
  simpa only [mul_div_cancel_right₀ _ (mul_ne_zero hy hy)] using h.div (IsSquare.mul_self y)

private theorem two_incident_classes_mod23 {D n n₀ n₂ h₀ h₂ k₀ k₂ σ : ℤ}
    {d₀ d₂ m₀ m₂ : ℕ}
    (prim : D.natAbs.Coprime n.natAbs) (sig : σ^2=1)
    (m0 : m₀≠0) (m2 : m₂≠0)
    (p0 : h₀*k₀=D^2*936056) (p2 : h₂*k₂=D^2*764246)
    (sum0 : h₀+k₀=n) (sum2 : h₂+k₂=n)
    (eq0 : 2*h₀=n+n₀) (eq2 : 2*h₂=n+n₂)
    (r0 : h₀=σ*(d₀ : ℤ)*(m₀ : ℤ)^2) (r2 : h₂=σ*(d₂ : ℤ)*(m₂ : ℤ)^2)
    (roots : (n₂ : ZMod 23)^2=(n₀ : ZMod 23)^2) :
    IsSquare ((d₀ : ZMod 23)*(d₂ : ZMod 23)) := by
  have sigz := congrArg (fun z : ℤ => (z : ZMod 23)) sig
  push_cast at sigz
  by_cases Dz : (D : ZMod 23)=0
  · have nn : (n : ZMod 23)≠0 := fun h => no_common_zero23 prim ⟨Dz,h⟩
    have sig_ne : (σ : ZMod 23)≠0 := by
      intro h
      rw [h] at sigz
      norm_num at sigz
    have sq0 := square_class_when_den_zero Dz (by decide : (936056 : ZMod 23)=2)
      sig m0 p0 sum0 r0
    have sq2 := square_class_when_den_zero Dz (by decide : (764246 : ZMod 23)=2)
      sig m2 p2 sum2 r2
    apply square_cancel23 (mul_ne_zero sig_ne nn)
    simpa only [mul_mul_mul_comm] using sq0.mul sq2
  · have p0z := congrArg (fun z : ℤ => (z : ZMod 23)) p0
    have p2z := congrArg (fun z : ℤ => (z : ZMod 23)) p2
    have r0z := congrArg (fun z : ℤ => (z : ZMod 23)) r0
    have r2z := congrArg (fun z : ℤ => (z : ZMod 23)) r2
    have e0z := congrArg (fun z : ℤ => (z : ZMod 23)) eq0
    have e2z := congrArg (fun z : ℤ => (z : ZMod 23)) eq2
    have s0z := congrArg (fun z : ℤ => (z : ZMod 23)) sum0
    push_cast at p0z p2z r0z r2z e0z e2z s0z
    have m0z : (m₀ : ZMod 23)≠0 := by
      intro h
      rw [h] at r0z
      rw [show (h₀ : ZMod 23)=0 by simpa using r0z] at p0z
      exact (mul_ne_zero (pow_ne_zero 2 Dz) (show (936056 : ZMod 23)≠0 by decide))
        (by simpa only [zero_mul] using p0z.symm)
    have m2z : (m₂ : ZMod 23)≠0 := by
      intro h
      rw [h] at r2z
      rw [show (h₂ : ZMod 23)=0 by simpa using r2z] at p2z
      exact (mul_ne_zero (pow_ne_zero 2 Dz) (show (764246 : ZMod 23)≠0 by decide))
        (by simpa only [zero_mul] using p2z.symm)
    have sprod : IsSquare ((h₀ : ZMod 23)*(h₂ : ZMod 23)) := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp roots with pos | neg
      · have he : (h₂ : ZMod 23)=(h₀ : ZMod 23) := by
          apply mul_left_cancel₀ (show (2 : ZMod 23) ≠ 0 by decide)
          linear_combination e2z-e0z+pos
        rw [he]
        exact IsSquare.mul_self _
      · have he : (h₂ : ZMod 23)=(k₀ : ZMod 23) := by
          apply mul_left_cancel₀ (show (2 : ZMod 23) ≠ 0 by decide)
          linear_combination e2z+e0z-2*s0z+neg
        rw [he,p0z]
        exact (show IsSquare ((D : ZMod 23)^2) from ⟨_,pow_two _⟩).mul
          ⟨5,by decide⟩
    apply square_cancel23 (mul_ne_zero m0z m2z)
    have equal : (h₀ : ZMod 23)*(h₂ : ZMod 23) =
        ((d₀ : ZMod 23)*(d₂ : ZMod 23))*
        (((m₀ : ZMod 23)*(m₂ : ZMod 23))*((m₀ : ZMod 23)*(m₂ : ZMod 23))) := by
      rw [r0z,r2z]
      linear_combination ((d₀ : ZMod 23)*(d₂ : ZMod 23))*
        ((m₀ : ZMod 23)*(m₂ : ZMod 23))^2*sigz
    rwa [← equal]

private def picked (b : Bool) (p : ℕ) : ℕ := if b then p else 1

private def squareResidue23 (n : ℕ) : Bool :=
  (List.range 23).any (fun r => (r*r)%23 == n%23)

private theorem squareResidue23_true {u w : ℕ}
    (h : IsSquare ((u : ZMod 23)*(w : ZMod 23))) : squareResidue23 (u*w)=true := by
  obtain ⟨r,hr⟩ := h
  have e := congrArg ZMod.val hr
  rw [← Nat.cast_mul,ZMod.val_natCast,ZMod.val_mul] at e
  exact List.any_eq_true.mpr ⟨r.val,List.mem_range.mpr (ZMod.val_lt r),beq_iff_eq.mpr e.symm⟩

private theorem allowed_primes {d G : ℕ} {s : Finset ℕ} (hG : G ≠ 0)
    (odd_d : Odd (d : ℤ)) (dvd : d ∣ G) (all : G.primeFactors = insert 2 s) :
    d.primeFactors ⊆ s := by
  intro q hq
  have pq := Nat.primeFactors_mono dvd hG hq
  rw [all] at pq
  rcases Finset.mem_insert.mp pq with rfl | h
  · exact False.elim ((Int.not_even_iff_odd.mpr odd_d)
      (even_iff_two_dvd.mpr (by exact_mod_cast (Nat.mem_primeFactors.mp hq).2.1)))
  · exact h

private theorem selected_product {d : ℕ} {s : Finset ℕ}
    (sf : Squarefree d) (subset : d.primeFactors ⊆ s) :
    d = ∏ i ∈ s, picked (decide (i ∈ d.primeFactors)) i := by
  have support : (s.filter (fun i => i ∈ d.primeFactors)) = d.primeFactors := by
    ext i
    exact Finset.mem_filter.trans ⟨fun h => h.2,fun h => ⟨subset h,h⟩⟩
  calc
    d = ∏ i ∈ (s.filter (fun i => i ∈ d.primeFactors)),i := by
      rw [support,Nat.prod_primeFactors_of_squarefree sf]
    _ = _ := by
      rw [Finset.prod_filter]
      apply Finset.prod_congr rfl
      intro i _
      by_cases h : i ∈ d.primeFactors <;> simp [picked,h]

private theorem apply_finite_obstruction {u v w : ℕ}
    (sfu : Squarefree u) (sfv : Squarefree v) (sfw : Squarefree w)
    (ou : Odd (u : ℤ)) (ov : Odd (v : ℤ)) (ow : Odd (w : ℤ))
    (du : u ∣ 936056) (dv : v ∣ 793640) (dw : w ∣ 764246)
    (equv : u%8=v%8) (zero : (u+w)%8=0)
    (sq : IsSquare ((u : ZMod 23)*(w : ZMod 23))) : False := by
  have su : u.primeFactors ⊆ {11,967} := allowed_primes (by decide) ou du (by decide +kernel)
  have sv : v.primeFactors ⊆ {5,19841} := allowed_primes (by decide) ov dv (by decide +kernel)
  have sw : w.primeFactors ⊆ {7,79,691} := allowed_primes (by decide) ow dw (by decide +kernel)
  let a := decide (11 ∈ u.primeFactors)
  let b := decide (967 ∈ u.primeFactors)
  let c := decide (5 ∈ v.primeFactors)
  let d := decide (19841 ∈ v.primeFactors)
  let e := decide (7 ∈ w.primeFactors)
  let f := decide (79 ∈ w.primeFactors)
  let g := decide (691 ∈ w.primeFactors)
  have ueq : u=picked a 11*picked b 967 := by
    simpa only [a,b,Finset.prod_insert (by decide : 11 ∉ ({967} : Finset ℕ)),
      Finset.prod_singleton] using selected_product sfu su
  have veq : v=picked c 5*picked d 19841 := by
    simpa only [c,d,Finset.prod_insert (by decide : 5 ∉ ({19841} : Finset ℕ)),
      Finset.prod_singleton] using selected_product sfv sv
  have weq : w=picked e 7*picked f 79*picked g 691 := by
    simpa only [e,f,g,Finset.prod_insert (by decide : 7 ∉ ({79,691} : Finset ℕ)),
      Finset.prod_insert (by decide : 79 ∉ ({691} : Finset ℕ)),Finset.prod_singleton,mul_assoc]
      using selected_product sfw sw
  have incompatible' := incompatible a b c d e f g
  change (((picked a 11*picked b 967)%8 == (picked c 5*picked d 19841)%8) &&
      (((picked a 11*picked b 967)+(picked e 7*picked f 79*picked g 691))%8 == 0) &&
      squareResidue23 ((picked a 11*picked b 967)*(picked e 7*picked f 79*picked g 691)))=false
    at incompatible'
  rw [← ueq,← veq,← weq] at incompatible'
  simp [equv,zero,squareResidue23_true sq] at incompatible'

private theorem product_of_halves {D n a h k G : ℤ}
    (half : 2*h=n+a) (diff : 2*k=n-a) (gap : n^2-a^2=4*G*D^2) :
    h*k=D^2*G := by
  apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
  calc
    4*(h*k)=(2*h)*(2*k) := by ring
    _=n^2-a^2 := by rw [half,diff]; ring
    _=4*(D^2*G) := by rw [gap]; ring

private theorem no_signed_numerators_967 {D n₀ n₁ n₂ n₃ k₀ k₁ k₂ k₃ : ℤ}
    (Dne : D≠0) (Do : Odd D) (prim : D.natAbs.Coprime n₃.natAbs)
    (n0 : n₀=D+4*k₀) (n1 : n₁=D+4*k₁) (n2 : n₂=D+4*k₂) (n3 : n₃=D+4*k₃)
    (gap1 : n₁^2-n₀^2=569664*D^2) (gap2 : n₂^2-n₀^2=687240*D^2)
    (gap3 : n₃^2-n₀^2=3744224*D^2) : False := by
  let h₀ := D+2*(k₀+k₃)
  let h₁ := D+2*(k₁+k₃)
  let h₂ := D+2*(k₂+k₃)
  let a₀ := 2*(k₃-k₀)
  let a₁ := 2*(k₃-k₁)
  let a₂ := 2*(k₃-k₂)
  let σ : ℤ := if 0<n₃ then 1 else -1
  have sign : σ = if 0<n₃ then 1 else -1 := rfl
  have sig : σ^2=1 := by dsimp [σ]; split_ifs <;> norm_num
  have tw0 : 2*h₀=n₃+n₀ := by dsimp [h₀]; rw [n0,n3]; ring
  have tw1 : 2*h₁=n₃+n₁ := by dsimp [h₁]; rw [n1,n3]; ring
  have tw2 : 2*h₂=n₃+n₂ := by dsimp [h₂]; rw [n2,n3]; ring
  have ta0 : 2*a₀=n₃-n₀ := by dsimp [a₀]; rw [n0,n3]; ring
  have ta1 : 2*a₁=n₃-n₁ := by dsimp [a₁]; rw [n1,n3]; ring
  have ta2 : 2*a₂=n₃-n₂ := by dsimp [a₂]; rw [n2,n3]; ring
  have p0 : h₀*a₀=D^2*936056 := product_of_halves tw0 ta0 (by linear_combination gap3)
  have p1 : h₁*a₁=D^2*793640 := product_of_halves tw1 ta1 (by linear_combination gap3-gap1)
  have p2 : h₂*a₂=D^2*764246 := product_of_halves tw2 ta2 (by linear_combination gap3-gap2)
  have sum0 : h₀+a₀=n₃ := by omega
  have sum1 : h₁+a₁=n₃ := by omega
  have sum2 : h₂+a₂=n₃ := by omega
  have od (k : ℤ) : Odd (D+2*k) := Do.add_even (Even.mul_right (by decide) k)
  obtain ⟨u,m₀,sfu,du,ou,om₀,repr0⟩ :=
    signed_half_class Dne (by decide) (od _) p0 sum0 prim sign
  obtain ⟨v,m₁,sfv,dv,ov,om₁,repr1⟩ :=
    signed_half_class Dne (by decide) (od _) p1 sum1 prim sign
  obtain ⟨w,m₂,sfw,dw,ow,om₂,repr2⟩ :=
    signed_half_class Dne (by decide) (od _) p2 sum2 prim sign
  have z1 := root_half_diff_mod_eight (A:=142416) (h:=h₁-h₀) Do n0 n1
    (by linear_combination gap1) (by omega)
  have z2 := root_half_diff_mod_eight (A:=171810) (h:=h₂-h₀) Do n0 n2
    (by linear_combination gap2) (by omega)
  have z3 := root_half_diff_mod_eight (A:=936056) (h:=h₀-n₀) Do n0 n3
    (by linear_combination gap3) (by omega)
  push_cast at z1 z2 z3
  have h01 : (h₀ : ZMod 8)=(h₁ : ZMod 8) := by
    rw [show (142416 : ZMod 8)=0 by decide,neg_zero,zero_mul] at z1
    exact (sub_eq_zero.mp z1).symm
  have sum02 : (h₀ : ZMod 8)+(h₂ : ZMod 8)=0 := by
    have n0z := congrArg (fun x : ℤ => (x : ZMod 8)) n0
    push_cast at n0z
    rw [show (171810 : ZMod 8)=2 by decide] at z2
    rw [show (936056 : ZMod 8)=0 by decide,neg_zero,zero_mul] at z3
    have zero8 : (k₀ : ZMod 8)*8=0 := by
      rw [show (8 : ZMod 8)=0 by decide,mul_zero]
    linear_combination z2+2*z3+2*n0z+zero8
  have eu := signed_class_mod_eight sig om₀ repr0
  have ev := signed_class_mod_eight sig om₁ repr1
  have ew := signed_class_mod_eight sig om₂ repr2
  have equv : u%8=v%8 := by
    have modEq : (u : ZMod 8)=(v : ZMod 8) := by rw [eu,ev,h01]
    simpa only [ZMod.val_natCast] using congrArg ZMod.val modEq
  have zero : (u+w)%8=0 := by
    have modEq : ((u+w : ℕ) : ZMod 8)=0 := by
      push_cast
      rw [eu,ew,← mul_add,sum02,mul_zero]
    simpa only [ZMod.val_natCast,ZMod.val_zero] using congrArg ZMod.val modEq
  have n02 : (n₂ : ZMod 23)^2=(n₀ : ZMod 23)^2 := by
    have zz := congrArg (fun z : ℤ => (z : ZMod 23)) gap2
    push_cast at zz
    rw [show (687240 : ZMod 23)=0 by decide,zero_mul] at zz
    exact sub_eq_zero.mp zz
  have m0ne : m₀≠0 := by rintro rfl; norm_num at om₀
  have m2ne : m₂≠0 := by rintro rfl; norm_num at om₂
  have sq := two_incident_classes_mod23 prim sig m0ne m2ne p0 p2 sum0 sum2 tw0 tw2 repr0 repr2 n02
  exact apply_finite_obstruction sfu sfv sfw ou ov ow du dv dw equv zero sq

/-- The 967 obstruction holds for any common rational translation and four unit roots. -/
theorem no_four_odd_rational_squares_967 :
    ¬ ∃ z r₀ r₁ r₂ r₃ : ℚ, OddRatio r₀ ∧ OddRatio r₁ ∧ OddRatio r₂ ∧ OddRatio r₃ ∧
      r₀^2=z ∧ r₁^2=z+569664 ∧ r₂^2=z+687240 ∧ r₃^2=z+3744224 := by
  rintro ⟨z,r₀,r₁,r₂,r₃,o0,o1,o2,o3,e0,e1,e2,e3⟩
  have sq1 : r₁^2=r₀^2+((569664 : ℤ) : ℚ) := by rw [e0]; exact e1
  have sq2 : r₂^2=r₀^2+((687240 : ℤ) : ℚ) := by rw [e0]; exact e2
  have sq3 : r₃^2=r₀^2+((3744224 : ℤ) : ℚ) := by rw [e0]; exact e3
  have d1 := same_root_den sq1
  have d2 := same_root_den sq2
  have d3 := same_root_den sq3
  let D : ℤ := r₀.den
  have Dne : D≠0 := Int.natCast_ne_zero.mpr r₀.den_nz
  have Do : Odd D := ((oddRatio_iff_reduced r₀).mp o0).2
  obtain ⟨n₀,k₀,h0,s0,_⟩ := signed_num D r₀.num Do ((oddRatio_iff_reduced r₀).mp o0).1
  obtain ⟨n₁,k₁,h1,s1,_⟩ := signed_num D r₁.num Do ((oddRatio_iff_reduced r₁).mp o1).1
  obtain ⟨n₂,k₂,h2,s2,_⟩ := signed_num D r₂.num Do ((oddRatio_iff_reduced r₂).mp o2).1
  obtain ⟨n₃,k₃,h3,s3,ab3⟩ := signed_num D r₃.num Do ((oddRatio_iff_reduced r₃).mp o3).1
  have prim : D.natAbs.Coprime n₃.natAbs := by
    dsimp [D]
    rw [ab3,← d3]
    exact r₃.reduced.symm
  exact no_signed_numerators_967 Dne Do prim h0 h1 h2 h3
    (by rw [s1,s0]; exact nums_square_difference d1 sq1)
    (by rw [s2,s0]; exact nums_square_difference d2 sq2)
    (by rw [s3,s0]; exact nums_square_difference d3 sq3)

theorem no_four_two_adic_unit_squares_967 :
    ¬ ∃ z r₀ r₁ r₂ r₃ : ℚ, r₀ ≠ 0 ∧ r₁ ≠ 0 ∧ r₂ ≠ 0 ∧ r₃ ≠ 0 ∧
      padicValRat 2 r₀=0 ∧ padicValRat 2 r₁=0 ∧ padicValRat 2 r₂=0 ∧ padicValRat 2 r₃=0 ∧
      r₀^2=z ∧ r₁^2=z+569664 ∧ r₂^2=z+687240 ∧ r₃^2=z+3744224 := by
  rintro ⟨z,r₀,r₁,r₂,r₃,n0,n1,n2,n3,v0,v1,v2,v3,e0,e1,e2,e3⟩
  exact no_four_odd_rational_squares_967
    ⟨z,r₀,r₁,r₂,r₃,(oddRatio_iff_padicValRat_two r₀ n0).mpr v0,
      (oddRatio_iff_padicValRat_two r₁ n1).mpr v1,
      (oddRatio_iff_padicValRat_two r₂ n2).mpr v2,
      (oddRatio_iff_padicValRat_two r₃ n3).mpr v3,e0,e1,e2,e3⟩

end OMA.S_mo_212985.Prime967

#print axioms OMA.S_mo_212985.Prime967.no_four_two_adic_unit_squares_967
