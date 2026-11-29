import DesviosBilateraisDoRetorno

namespace OMA.S_mo_212985.ThreeIndexCollinearity

/-- The prime slope cancels from the determinant of the two rank displacements. -/
theorem scaled_minor_bound {a p r s x y Er Es : ℤ}
    (a0 : 0 ≤ a) (r0 : 0 ≤ r) (s0 : 0 ≤ s)
    (eR : |x * a - r * p| ≤ Er) (eS : |y * a - s * p| ≤ Es) :
    a * |s * x - r * y| ≤ s * Er + r * Es := by
  have eq : a * |s * x - r * y| = |s * (x * a - r * p) - r * (y * a - s * p)| := by
    rw [show s * (x * a - r * p) - r * (y * a - s * p) = a * (s * x - r * y) by ring,
      abs_mul, abs_of_nonneg a0]
  rw [eq]
  calc
    _ ≤ |s * (x * a - r * p)| + |r * (y * a - s * p)| := by
      simpa only [sub_eq_add_neg, abs_neg] using
        abs_add_le (s * (x * a - r * p)) (-(r * (y * a - s * p)))
    _ ≤ _ := by
      rw [abs_mul, abs_mul, abs_of_nonneg s0, abs_of_nonneg r0]
      exact add_le_add (mul_le_mul_of_nonneg_left eR s0) (mul_le_mul_of_nonneg_left eS r0)

/-- A common divisor of the prime-rank offsets divides each rank minor. -/
theorem minor_eq_zero_of_dvd {a d r s x y : ℤ} (a0 : 0 ≤ a) (dr : d ∣ r) (ds : d ∣ s)
    (strict : a * |s * x - r * y| < a * d) : s * x = r * y := by
  by_contra ne
  have divides : d ∣ s * x - r * y := dvd_sub (dvd_mul_of_dvd_left ds _) (dvd_mul_of_dvd_left dr _)
  have min_abs : d ≤ |s * x - r * y| :=
    Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr ne)) ((dvd_abs _ _).mpr divides)
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_left min_abs a0)) strict

private theorem third_minor {r s u u' v v' : ℤ} (r_ne : r ≠ 0)
    (hu : s * u = r * u') (hv : s * v = r * v') : u * v' = u' * v := by
  apply mul_left_cancel₀ r_ne
  linear_combination v * hu - u * hv

theorem collinear_of_minor_bounds_dvd {t B r s u u' v v' d E : ℤ} {F : ℤ}
    (r0 : 0 < r) (t0 : 0 ≤ t) (B0 : 0 ≤ B) (dr : d ∣ r) (ds : d ∣ s)
    (Tbound : t * |s * u - r * u'| ≤ E) (Tsmall : E < t * d)
    (Cbound : B * |s * v - r * v'| ≤ F) (Csmall : F < B * d) :
    s * u = r * u' ∧ s * v = r * v' ∧ u * v' = u' * v := by
  have hu := minor_eq_zero_of_dvd t0 dr ds (Tbound.trans_lt Tsmall)
  have hv := minor_eq_zero_of_dvd B0 dr ds (Cbound.trans_lt Csmall)
  exact ⟨hu, hv, third_minor r0.ne' hu hv⟩

/-- The unit threshold forces collinearity of all three coordinates. -/
theorem collinear_of_minor_bounds {t B r s u u' v v' Er Es Fr Fs : ℤ}
    (r0 : 0 < r) (t0 : 0 < t) (B0 : 0 < B)
    (Tbound : t * |s * u - r * u'| ≤ s * Er + r * Es) (Tsmall : s * Er + r * Es < t)
    (Cbound : B * |s * v - r * v'| ≤ s * Fr + r * Fs) (Csmall : s * Fr + r * Fs < B) :
    s * u = r * u' ∧ s * v = r * v' ∧ u * v' = u' * v :=
  collinear_of_minor_bounds_dvd r0 t0.le B0.le (one_dvd r) (one_dvd s)
    Tbound (by simpa only [mul_one] using Tsmall) Cbound (by simpa only [mul_one] using Csmall)

/-- The exact divisibility threshold is strengthened by `gcd r s`. -/
theorem collinear_of_minor_bounds_gcd {t B r s u u' v v' E F : ℤ}
    (r0 : 0 < r) (t0 : 0 < t) (B0 : 0 < B)
    (Tbound : t * |s * u - r * u'| ≤ E) (Tsmall : E < t * (Int.gcd r s : ℤ))
    (Cbound : B * |s * v - r * v'| ≤ F) (Csmall : F < B * (Int.gcd r s : ℤ)) :
    s * u = r * u' ∧ s * v = r * v' ∧ u * v' = u' * v :=
  collinear_of_minor_bounds_dvd r0 t0.le B0.le (Int.gcd_dvd_left r s) (Int.gcd_dvd_right r s)
    Tbound Tsmall Cbound Csmall

/-- An exact hit bounds its linear displacement error by the larger remainder cap. -/
theorem local_error {a p r x U D Ucap Dcap : ℤ} (hit : x * a + U = r * p + D)
    (Ubound : 0 ≤ U ∧ U ≤ Ucap) (Dbound : 0 ≤ D ∧ D ≤ Dcap) :
    |x * a - r * p| ≤ max Dcap Ucap := by
  rw [show x * a - r * p = D - U by linarith only [hit]]
  exact abs_sub_le_of_nonneg_of_le Dbound.1 (Dbound.2.trans (le_max_left _ _))
    Ubound.1 (Ubound.2.trans (le_max_right _ _))

theorem minor_bound_of_hits {a p r s x y Ur Us Dr Ds UcapR UcapS DcapR DcapS : ℤ}
    (a0 : 0 ≤ a) (r0 : 0 ≤ r) (s0 : 0 ≤ s)
    (hitR : x * a + Ur = r * p + Dr) (hitS : y * a + Us = s * p + Ds)
    (Urbound : 0 ≤ Ur ∧ Ur ≤ UcapR) (Usbound : 0 ≤ Us ∧ Us ≤ UcapS)
    (Drbound : 0 ≤ Dr ∧ Dr ≤ DcapR) (Dsbound : 0 ≤ Ds ∧ Ds ≤ DcapS) :
    a * |s * x - r * y| ≤ s * max DcapR UcapR + r * max DcapS UcapS :=
  scaled_minor_bound a0 r0 s0 (local_error hitR Urbound Drbound) (local_error hitS Usbound Dsbound)

/-- Conditional collinearity directly from the four exact hit equations and their caps. -/
theorem collinear_of_hit_caps
    {t B p r s u u' v v' Ur Us Vr Vs Dr Ds UcapR UcapS VcapR VcapS DcapR DcapS : ℤ}
    (t0 : 0 < t) (B0 : 0 < B) (r0 : 0 < r) (s0 : 0 < s)
    (T₁ : u * t + Ur = r * p + Dr) (T₂ : u' * t + Us = s * p + Ds)
    (C₁ : v * B + Vr = r * p + Dr) (C₂ : v' * B + Vs = s * p + Ds)
    (Urbound : 0 ≤ Ur ∧ Ur ≤ UcapR) (Usbound : 0 ≤ Us ∧ Us ≤ UcapS)
    (Vrbound : 0 ≤ Vr ∧ Vr ≤ VcapR) (Vsbound : 0 ≤ Vs ∧ Vs ≤ VcapS)
    (Drbound : 0 ≤ Dr ∧ Dr ≤ DcapR) (Dsbound : 0 ≤ Ds ∧ Ds ≤ DcapS)
    (Tsmall : s * max DcapR UcapR + r * max DcapS UcapS < t * (Int.gcd r s : ℤ))
    (Csmall : s * max DcapR VcapR + r * max DcapS VcapS < B * (Int.gcd r s : ℤ)) :
    s * u = r * u' ∧ s * v = r * v' ∧ u * v' = u' * v :=
  collinear_of_minor_bounds_gcd r0 t0 B0
    (minor_bound_of_hits t0.le r0.le s0.le T₁ T₂ Urbound Usbound Drbound Dsbound) Tsmall
    (minor_bound_of_hits B0.le r0.le s0.le C₁ C₂ Vrbound Vsbound Drbound Dsbound) Csmall

private theorem coordinate_multiplier {a b x y : ℤ} (a_ne : a ≠ 0) (coprime : Int.gcd a b = 1)
    (line : b * x = a * y) : ∃ m : ℤ, x = a * m ∧ y = b * m := by
  have divides : a ∣ b * x := ⟨y, line⟩
  obtain ⟨m, hm⟩ := Int.dvd_of_dvd_mul_right_of_gcd_one divides coprime
  refine ⟨m, hm, ?_⟩
  apply mul_left_cancel₀ a_ne
  linear_combination b * hm - line

/-- Primitive rank offsets give common integer multipliers in the two lower coordinates. -/
theorem primitive_steps {r s u u' v v' : ℤ} (r0 : 0 < r)
    (hu : s * u = r * u') (hv : s * v = r * v') :
    ∃ a b m n : ℤ, Int.gcd a b = 1 ∧ r = a * (Int.gcd r s : ℤ) ∧ s = b * (Int.gcd r s : ℤ) ∧
      u = a * m ∧ u' = b * m ∧ v = a * n ∧ v' = b * n := by
  have dg := Int.gcd_pos_of_ne_zero_left s r0.ne'
  have d_ne : (Int.gcd r s : ℤ) ≠ 0 := by exact_mod_cast dg.ne'
  obtain ⟨a, b, coprime, rfac, sfac⟩ := Int.exists_gcd_one dg
  have a_ne : a ≠ 0 := by
    intro zero
    exact r0.ne' (by simpa [zero] using rfac)
  have reduce {x y : ℤ} (h : s * x = r * y) : b * x = a * y := by
    apply mul_right_cancel₀ d_ne
    calc
      _ = (b * (Int.gcd r s : ℤ)) * x := by ring
      _ = (a * (Int.gcd r s : ℤ)) * y := by rwa [← sfac, ← rfac]
      _ = _ := by ring
  obtain ⟨m, mu, mu'⟩ := coordinate_multiplier a_ne coprime (reduce hu)
  obtain ⟨n, nv, nv'⟩ := coordinate_multiplier a_ne coprime (reduce hv)
  exact ⟨a, b, m, n, coprime, rfac, sfac, mu, mu', nv, nv'⟩

/-- The exact second moment of three triangular sums on an integral index line. -/
theorem triangular_moment {t a b m S0 Sa Sb : ℤ}
    (base0 : 0 ≤ t) (a0 : 0 ≤ t + a * m) (b0 : 0 ≤ t + b * m)
    (base : S0 = Progress.total t) (atA : Sa = Progress.total (t + a * m))
    (atB : Sb = Progress.total (t + b * m)) :
    2 * (a * (Sb - S0) - b * (Sa - S0)) = a * b * (b - a) * m ^ 2 := by
  rw [base, atA, atB, BilateralReturn.total_displacement t (a * m) base0 a0,
    BilateralReturn.total_displacement t (b * m) base0 b0]
  have twiceA := BilateralReturn.twice_H (a * m)
  have twiceB := BilateralReturn.twice_H (b * m)
  linear_combination a * twiceB - b * twiceA

/-- A block of primes above two has the parity of its length. -/
theorem odd_prime_block_parity (block : List ℕ)
    (all : ∀ q ∈ block, 2 < q ∧ q.Prime) :
    (block.sum : ℤ) ≡ (block.length : ℤ) [ZMOD 2] := by
  induction block with
  | nil => rfl
  | cons q tail ih =>
    obtain ⟨q2, qp⟩ := all q (List.mem_cons_self ..)
    have odd := qp.eq_two_or_odd.resolve_left (by omega)
    have head : (q : ℤ) ≡ 1 [ZMOD 2] := by
      change (q : ℤ) % 2 = 1 % 2
      omega
    have tailParity := ih (fun x mem => all x (List.mem_cons_of_mem q mem))
    simpa only [List.sum_cons, List.length_cons, Nat.cast_succ, Nat.cast_add, add_comm]
      using head.add tailParity

/-- The two rank blocks contribute their parities as explicit hypotheses. -/
theorem equally_spaced_hit_parity {t m k : ℤ}
    (t0 : 0 ≤ t) (tm0 : 0 ≤ t + m) (tm20 : 0 ≤ t + 2 * m)
    (step₁ : Progress.total (t + m) - Progress.total t ≡ k [ZMOD 2])
    (step₂ : Progress.total (t + 2 * m) - Progress.total (t + m) ≡ k [ZMOD 2]) :
    Even m ∧ m ≡ 2 * k [ZMOD 4] := by
  have moment := triangular_moment (a := 1) (b := 2) (m := m)
    (Sa := Progress.total (t + m)) t0 (by simpa only [one_mul] using tm0) tm20
    rfl (by rw [one_mul]) rfl
  norm_num at moment
  have second : (Progress.total (t + 2 * m) - Progress.total (t + m)) -
      (Progress.total (t + m) - Progress.total t) = m ^ 2 := by
    linarith only [moment]
  have sq_even : (m ^ 2 : ℤ) % 2 = 0 := by
    have mod := step₂.sub step₁
    rw [second, sub_self] at mod
    exact mod
  have m_even : m % 2 = 0 := by
    rw [pow_two, Int.mul_emod] at sq_even
    rcases (show m % 2 = 0 ∨ m % 2 = 1 by omega) with even | odd
    · exact even
    · norm_num [odd] at sq_even
  have dvd : (2 : ℤ) ∣ m := Int.dvd_of_emod_eq_zero m_even
  refine ⟨even_iff_two_dvd.mpr dvd, ?_⟩
  obtain ⟨c, hc⟩ := dvd
  have curvature : BilateralReturn.H m = c * (2 * c + 1) := by
    have formula : 2 * BilateralReturn.H m = (2 * c) * (2 * c + 1) :=
      (BilateralReturn.twice_H m).trans (by rw [hc])
    linarith only [formula]
  have first : Progress.total (t + m) - Progress.total t = c + 2 * (c * t + c ^ 2) := by
    rw [BilateralReturn.total_displacement t m t0 tm0, curvature, hc]
    ring
  change (Progress.total (t + m) - Progress.total t) % 2 = k % 2 at step₁
  rw [first] at step₁
  have same : c ≡ k [ZMOD 2] := by
    change c % 2 = k % 2
    omega
  obtain ⟨w, hw⟩ := Int.modEq_iff_dvd.mp same
  exact Int.modEq_iff_dvd.mpr ⟨w, by omega⟩

#print axioms scaled_minor_bound
#print axioms minor_eq_zero_of_dvd
#print axioms collinear_of_minor_bounds_dvd
#print axioms collinear_of_minor_bounds
#print axioms collinear_of_minor_bounds_gcd
#print axioms local_error
#print axioms minor_bound_of_hits
#print axioms collinear_of_hit_caps
#print axioms primitive_steps
#print axioms triangular_moment
#print axioms odd_prime_block_parity
#print axioms equally_spaced_hit_parity

end OMA.S_mo_212985.ThreeIndexCollinearity
