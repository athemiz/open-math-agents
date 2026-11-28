import BaseDaProva
import Mathlib.Algebra.Field.ZMod

namespace OMA.S_mo_212985.TranslatedPrefixes

open Progress

private theorem triangle_difference (a c : ℕ) :
    ((c : ℤ) - (a : ℤ))*((c : ℤ) + (a : ℤ) + 1) = 2*(total c - total a) := by
  nlinarith only [twice_total a, twice_total c]

private theorem roots_of_translated_total {p x y : ℕ} {k : ℤ}
    (hp : p.Prime) (translated : total x = total y + k*(p : ℤ)) :
    (x : ZMod p) = (y : ZMod p) ∨ (x : ZMod p) = -(y : ZMod p) - 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have factor : ((x : ℤ) - (y : ℤ))*((x : ℤ) + (y : ℤ) + 1) = 2*k*(p : ℤ) := by
    rw [triangle_difference y x, translated]
    ring
  have modFactor := congrArg (fun n : ℤ => (n : ZMod p)) factor
  push_cast at modFactor
  have vanishes : ((x : ZMod p) - (y : ZMod p))*((x : ZMod p) + (y : ZMod p) + 1) = 0 := by
    simpa only [ZMod.natCast_self, mul_zero] using modFactor
  rcases mul_eq_zero.mp vanishes with same | reflected
  · exact Or.inl (sub_eq_zero.mp same)
  · exact Or.inr (by linear_combination reflected)

private theorem eq_of_zmod_eq_of_small_difference {p : ℕ} {x w : ℤ}
    (eq : (x : ZMod p) = (w : ZMod p)) (small : |x - w| < (p : ℤ)) : x = w := by
  have dvd : (p : ℤ) ∣ x - w := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (by
    rw [Int.cast_sub, eq, sub_self])
  exact sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd dvd small)

/-- The two translated triangular totals determine their original indices.
The only size bound is on the original upper index. -/
theorem translated_prefixes_unique {p t B a c : ℕ} {Y U k : ℤ}
    (hp : p.Prime) (size : 2*B < p) (order : t < B)
    (at_t : total t = Y) (at_B : total B = Y+U)
    (at_a : total a = Y+k*(p : ℤ)) (at_c : total c = Y+U+k*(p : ℤ)) :
    a = t ∧ c = B ∧ k = 0 := by
  have original : ((B : ℤ)-(t : ℤ))*((B : ℤ)+(t : ℤ)+1) = 2*U := by
    rw [triangle_difference t B, at_B, at_t]
    ring
  have translated : ((c : ℤ)-(a : ℤ))*((c : ℤ)+(a : ℤ)+1) = 2*U := by
    rw [triangle_difference a c, at_c, at_a]
    ring
  have u_pos : 0 < 2*U := by
    rw [← original]
    exact mul_pos (by omega) (by positivity)
  have ac : a < c := by
    by_contra! wrong
    have nonpositive : ((c : ℤ)-(a : ℤ))*((c : ℤ)+(a : ℤ)+1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by omega) (by positivity)
    omega
  let d := c-a
  let h := B-t
  let J := B+t+1
  have dc : (d : ℤ) = (c : ℤ)-(a : ℤ) := Nat.cast_sub ac.le
  have hh : (h : ℤ) = (B : ℤ)-(t : ℤ) := Nat.cast_sub order.le
  have jc : (J : ℤ) = (B : ℤ)+(t : ℤ)+1 := by simp [J]
  have d_pos : 0 < d := by dsimp [d]; omega
  have h_pos : 0 < h := by dsimp [h]; omega
  have h_le : h ≤ B := by dsimp [h]; omega
  have J_gt : B < J := by dsimp [J]; omega
  have J_le : J ≤ 2*B := by dsimp [J]; omega
  have hJ : h+J = 2*B+1 := by dsimp [h,J]; omega
  have alt_factor : (d : ℤ)*((c : ℤ)+(a : ℤ)+1) = 2*U := by
    rw [dc]
    exact translated
  have orig_factor : (h : ℤ)*(J : ℤ) = 2*U := by
    rw [hh,jc]
    exact original
  have d_bound : (d : ℤ)*((d : ℤ)+1) ≤ 2*U := by
    rw [← alt_factor]
    exact mul_le_mul_of_nonneg_left (by rw [dc]; omega) (Int.natCast_nonneg d)
  have U_bound : 2*U ≤ (B : ℤ)*((B : ℤ)+1) := by
    have tn : 0 ≤ (t : ℤ)*((t : ℤ)+1) := by positivity
    nlinarith only [twice_total t, twice_total B, at_t, at_B, tn]
  -- Equality d = B is allowed, in particular when t = 0.
  have d_le : d ≤ B := by
    by_contra! greater
    have product_pos := mul_pos (show 0 < (d : ℤ)-(B : ℤ) by omega)
      (show 0 < (d : ℤ)+(B : ℤ)+1 by positivity)
    nlinarith only [d_bound, U_bound, product_pos]
  have d_dvd : d ∣ h*J := by
    have same : (h : ℤ)*(J : ℤ) = (d : ℤ)*((c : ℤ)+(a : ℤ)+1) :=
      orig_factor.trans alt_factor.symm
    refine ⟨c+a+1, ?_⟩
    exact_mod_cast same
  have a_trans : total a = total t + k*(p : ℤ) := by rwa [at_t]
  have c_trans : total c = total B + k*(p : ℤ) := by rwa [at_B]
  have d_mod : (d : ZMod p) = (c : ZMod p)-(a : ZMod p) := Nat.cast_sub ac.le
  have h_mod : (h : ZMod p) = (B : ZMod p)-(t : ZMod p) := Nat.cast_sub order.le
  have J_mod : (J : ZMod p) = (B : ZMod p)+(t : ZMod p)+1 := by simp [J]
  have alternatives : (d : ZMod p) = (h : ZMod p) ∨
      (d : ZMod p) = -(h : ZMod p) ∨
      (d : ZMod p) = (J : ZMod p) ∨
      (d : ZMod p) = -(J : ZMod p) := by
    rcases roots_of_translated_total hp a_trans with a_eq | a_eq <;>
      rcases roots_of_translated_total hp c_trans with c_eq | c_eq
    · exact Or.inl (by rw [d_mod,h_mod,a_eq,c_eq])
    · exact Or.inr (Or.inr (Or.inr (by rw [d_mod,J_mod,a_eq,c_eq]; ring)))
    · exact Or.inr (Or.inr (Or.inl (by rw [d_mod,J_mod,a_eq,c_eq]; ring)))
    · exact Or.inr (Or.inl (by rw [d_mod,h_mod,a_eq,c_eq]; ring))
  have same_gap : d = h := by
    rcases alternatives with same | reflected | plus | minus
    · have eq : (d : ℤ) = (h : ℤ) :=
        eq_of_zmod_eq_of_small_difference (by simpa only [Int.cast_natCast] using same)
          (abs_lt.mpr ⟨by omega, by omega⟩)
      exact_mod_cast eq
    · have eq : (d : ℤ) = -(h : ℤ) :=
        eq_of_zmod_eq_of_small_difference
          (by simpa only [Int.cast_natCast, Int.cast_neg] using reflected)
          (abs_lt.mpr ⟨by omega, by omega⟩)
      omega
    · have eq : (d : ℤ) = (J : ℤ) :=
        eq_of_zmod_eq_of_small_difference (by simpa only [Int.cast_natCast] using plus)
          (abs_lt.mpr ⟨by omega, by omega⟩)
      omega
    · have dJ_div : p ∣ d+J := (ZMod.natCast_eq_zero_iff _ p).mp (by
        rw [Nat.cast_add, minus, neg_add_cancel])
      have dJ_eq : d+J = p := Nat.eq_of_dvd_of_lt_two_mul (by omega) dJ_div (by omega)
      have cop : d.Coprime J := by
        apply Nat.coprime_self_add_right.mp
        rw [dJ_eq]
        exact (Nat.coprime_of_lt_prime d_pos.ne' (by omega) hp).symm
      have d_le_h := Nat.le_of_dvd h_pos (cop.dvd_of_dvd_mul_right d_dvd)
      omega
  have sum_same : (c : ℤ)+(a : ℤ)+1 = (J : ℤ) := by
    apply mul_left_cancel₀ (show (h : ℤ) ≠ 0 by omega)
    rw [← same_gap, alt_factor, same_gap, orig_factor]
  have diff_same : (c : ℤ)-(a : ℤ) = (B : ℤ)-(t : ℤ) := by
    rw [← dc, ← hh, same_gap]
  have same_a : a = t := by omega
  have same_c : c = B := by omega
  have zero_product : k*(p : ℤ) = 0 := by
    rw [same_a, at_t] at at_a
    omega
  exact ⟨same_a, same_c, (mul_eq_zero.mp zero_product).resolve_right (by exact_mod_cast hp.ne_zero)⟩

/-- For modulus \(2B-1=2r+1\), a nonzero common translation is possible.
The construction therefore also applies whenever \(2r+1\) is prime. -/
theorem translation_at_two_mul_sub_one (r : ℕ) (hr : 2 ≤ r) :
    (3*r-1 : ℕ) ≠ r-2 ∧
    total ((3*r-1 : ℕ) : ℤ) =
      total ((r-2 : ℕ) : ℤ) + (2*(r : ℤ)-1)*(2*(r : ℤ)+1) ∧
    total ((3*r : ℕ) : ℤ) =
      total ((r+1 : ℕ) : ℤ) + (2*(r : ℤ)-1)*(2*(r : ℤ)+1) := by
  refine ⟨by omega, ?_, ?_⟩
  · have ha := twice_total (3*r-1)
    have ht := twice_total (r-2)
    push_cast [Nat.cast_sub (by omega : 1 ≤ 3*r), Nat.cast_sub hr] at ha ht ⊢
    nlinarith only [ha,ht]
  · have hc := twice_total (3*r)
    have hb := twice_total (r+1)
    push_cast at hc hb ⊢
    nlinarith only [hc,hb]

#print axioms translated_prefixes_unique
#print axioms translation_at_two_mul_sub_one

end OMA.S_mo_212985.TranslatedPrefixes
