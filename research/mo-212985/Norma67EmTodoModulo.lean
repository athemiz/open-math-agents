import NormaDoSalto67
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic

namespace OMA.S_mo_212985.JumpNorm67

/-- An integer congruent to 1 modulo 8 has an odd square root modulo every power of 2. -/
private theorem square_root_two_pow (c : ℤ) (base : (8 : ℤ) ∣ 1 - c) (k : ℕ) :
    ∃ x : ℤ, Odd x ∧ (2 : ℤ) ^ k ∣ x ^ 2 - c := by
  have lift (n : ℕ) : ∃ x : ℤ, Odd x ∧ (2 : ℤ) ^ (n + 3) ∣ x ^ 2 - c := by
    induction n with
    | zero => exact ⟨1, by decide, by simpa using base⟩
    | succ n ih =>
      obtain ⟨x, xOdd, q, hq⟩ := ih
      have p1 : (2 : ℤ) ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ, mul_comm]
      have p2 : (2 : ℤ) ^ (n + 2) = 2 * 2 ^ (n + 1) := by
        rw [show n + 2 = (n + 1) + 1 by omega, pow_succ, mul_comm]
      have p3 : (2 : ℤ) ^ (n + 3) = 2 * 2 ^ (n + 2) := by
        rw [show n + 3 = (n + 2) + 1 by omega, pow_succ, mul_comm]
      have p4 : (2 : ℤ) ^ (n + 1 + 3) = 2 * 2 ^ (n + 3) := by
        rw [show n + 1 + 3 = (n + 3) + 1 by omega, pow_succ, mul_comm]
      rcases Int.even_or_odd q with ⟨w, hw⟩ | ⟨w, hw⟩
      · refine ⟨x, xOdd, w, ?_⟩
        rw [hq, hw, p4]
        ring
      · obtain ⟨v, hv⟩ := xOdd
        refine ⟨x + 2 ^ (n + 2), ⟨v + 2 ^ (n + 1), ?_⟩, w + v + 1 + 2 ^ n, ?_⟩
        · rw [hv, p2]
          ring
        calc
          _ = (x ^ 2 - c) + 2 * 2 ^ (n + 2) * (x + 2 ^ (n + 1)) := by rw [p2]; ring
          _ = 2 ^ (n + 3) * (q + x + 2 ^ (n + 1)) := by rw [hq, p3]; ring
          _ = _ := by rw [p4, hw, hv, p1]; ring
  obtain ⟨x, xOdd, hx⟩ := lift k
  have factor : (2 : ℤ) ^ k ∣ 2 ^ (k + 3) := ⟨8, by rw [pow_add]; norm_num⟩
  exact ⟨x, xOdd, factor.trans hx⟩

private theorem norm_odd {m : ℕ} (hm : Odd m) :
    ∃ x y : ZMod m, x ^ 2 - 4009 * y ^ 2 = 536 := by
  have hcop : Nat.Coprime 4 m := by
    simpa using (Nat.coprime_pow_left_iff (by decide : 0 < 2) 2 m).2 hm.coprime_two_left
  let u : ZMod m := (4 : ZMod m)⁻¹
  have hu : (4 : ZMod m) * u = 1 := by
    simpa [u] using ZMod.coe_mul_inv_eq_one 4 hcop
  refine ⟨1965 * u, 31 * u, ?_⟩
  calc
    _ = (536 : ZMod m) * ((4 * u) ^ 2) := by ring
    _ = _ := by rw [hu]; simp

private theorem norm_two_pow (k : ℕ) :
    ∃ x y : ZMod (2 ^ k), x ^ 2 - 4009 * y ^ 2 = 536 := by
  obtain ⟨x, _, hx⟩ := square_root_two_pow 4545 (by decide) k
  have cast_zero := (ZMod.intCast_zmod_eq_zero_iff_dvd (x ^ 2 - 4545) (2 ^ k)).2 (by simpa using hx)
  push_cast at cast_zero
  have square : (x : ZMod (2 ^ k)) ^ 2 = 4545 := sub_eq_zero.mp cast_zero
  refine ⟨(x : ZMod (2 ^ k)), 1, ?_⟩
  rw [square]
  ring

/-- The jump norm at 67 has a solution modulo every positive integer. -/
theorem exists_zmod_norm_536 {m : ℕ} (hm : 0 < m) :
    ∃ x y : ZMod m, x ^ 2 - 4009 * y ^ 2 = 536 := by
  obtain ⟨k, d, odd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hm.ne'
  obtain ⟨x₂, y₂, eq₂⟩ := norm_two_pow k
  obtain ⟨xₒ, yₒ, eqₒ⟩ := norm_odd odd
  have cop : Nat.Coprime (2 ^ k) d := odd.coprime_two_left.pow_left k
  let crt := ZMod.chineseRemainder cop
  refine ⟨crt.symm (x₂, xₒ), crt.symm (y₂, yₒ), crt.injective ?_⟩
  simp only [map_sub, map_pow, map_mul, map_ofNat, RingEquiv.apply_symm_apply]
  exact Prod.ext eq₂ eqₒ

theorem exists_int_congruence_norm_536 {m : ℕ} (hm : 0 < m) :
    ∃ x y : ℤ, (m : ℤ) ∣ x ^ 2 - 4009 * y ^ 2 - 536 := by
  obtain ⟨x, y, eq⟩ := exists_zmod_norm_536 hm
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨b, rfl⟩ := ZMod.intCast_surjective y
  refine ⟨a, b, (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp ?_⟩
  push_cast
  exact sub_eq_zero.mpr eq

/-- All finite moduli admit a solution, yet the same equation has no solution in ℤ. -/
theorem modular_but_not_integer_norm_536 :
    (∀ m : ℕ, 0 < m → ∃ x y : ZMod m, x ^ 2 - 4009 * y ^ 2 = 536) ∧
    ¬ ∃ x y : ℤ, x ^ 2 - 4009 * y ^ 2 = 536 := by
  refine ⟨fun _ hm => exists_zmod_norm_536 hm, ?_⟩
  rintro ⟨x, y, h⟩
  exact no_integer_norm_536 x y h

#print axioms exists_zmod_norm_536
#print axioms exists_int_congruence_norm_536
#print axioms modular_but_not_integer_norm_536

end OMA.S_mo_212985.JumpNorm67
