import Mathlib.Data.Nat.Factorization.Basic

namespace OMA.S_mo_212985.PrimitiveCofactor

private theorem complement_eq_of_not_dvd {r a : ℕ} (hr : r.Prime) (ha : ¬ r ∣ a) :
    ordCompl[r] a = a :=
  (Nat.ordCompl_eq_self_iff_zero_or_not_dvd a hr).mpr (Or.inr ha)

private theorem le_mul_complements_of_free {r x a b : ℕ} (hr : r.Prime)
    (ha : 0 < a) (hb : 0 < b)
    (free : (¬ r ∣ a) ∧ x ≤ a ∨ (¬ r ∣ b) ∧ x ≤ b) :
    x ≤ ordCompl[r] a * ordCompl[r] b := by
  rcases free with ⟨hfree, hx⟩ | ⟨hfree, hx⟩
  · rw [complement_eq_of_not_dvd hr hfree]
    exact hx.trans (Nat.le_mul_of_pos_right _ (Nat.ordCompl_pos r hb.ne'))
  · rw [complement_eq_of_not_dvd hr hfree]
    exact hx.trans (Nat.le_mul_of_pos_left _ (Nat.ordCompl_pos r ha.ne'))

/-- The part of the primitive four-factor product free of `r` is at least `h * D`. -/
theorem lower_product_le_complement {h J D E r : ℕ}
    (hh : 0 < h) (hJ : h < J) (hD : h ≤ D) (hsum : h + E = J + D)
    (hprim : (h.gcd J).gcd (D.gcd E) = 1) (hr : r.Prime) :
    h * D ≤ ordCompl[r] (h * J * D * E) := by
  have hDpos := hh.trans_le hD
  have hJpos := hh.trans hJ
  have hDE : D < E := by omega
  have hEpos := hDpos.trans hDE
  have hgap : E - D = J - h := by omega
  have no_four (hh' : r ∣ h) (hJ' : r ∣ J) (hD' : r ∣ D) (hE' : r ∣ E) : False := by
    have hone := Nat.dvd_gcd (Nat.dvd_gcd hh' hJ') (Nat.dvd_gcd hD' hE')
    rw [hprim] at hone
    exact hr.not_dvd_one hone
  simp only [Nat.ordCompl_mul]
  by_cases upper : r ∣ D ∧ r ∣ E
  · obtain ⟨hdvdD, hdvdE⟩ := upper
    have hfree : ¬ r ∣ h := by
      intro hdvdh
      have hsum' : r ∣ J + D := hsum ▸ Nat.dvd_add hdvdh hdvdE
      exact no_four hdvdh ((Nat.dvd_add_iff_left hdvdD).mpr hsum') hdvdD hdvdE
    have hJfree : ¬ r ∣ J := by
      intro hdvdJ
      have hsum' : r ∣ h + E := hsum ▸ Nat.dvd_add hdvdJ hdvdD
      exact hfree ((Nat.dvd_add_iff_left hdvdE).mpr hsum')
    have from_gap {L : ℕ} (hDL : D ≤ L) (hL : ordProj[r] L ∣ J - h) :
        D ≤ J * ordCompl[r] L := by
      have hpow : ordProj[r] L ≤ J :=
        (Nat.le_of_dvd (Nat.sub_pos_of_lt hJ) hL).trans (Nat.sub_le _ _)
      calc
        D ≤ L := hDL
        _ = ordProj[r] L * ordCompl[r] L := (Nat.ordProj_mul_ordCompl_eq_self L r).symm
        _ ≤ J * ordCompl[r] L := Nat.mul_le_mul_right _ hpow
    have upper_bound : D ≤ J * (ordCompl[r] D * ordCompl[r] E) := by
      rcases le_total (D.factorization r) (E.factorization r) with hv | hv
      · have hproj : ordProj[r] D ∣ E :=
          (hr.pow_dvd_iff_le_factorization hEpos.ne').mpr hv
        have hdiv : ordProj[r] D ∣ J - h := by
          simpa only [hgap] using Nat.dvd_sub hproj (Nat.ordProj_dvd D r)
        exact (from_gap le_rfl hdiv).trans (Nat.mul_le_mul_left J
          (Nat.le_mul_of_pos_right _ (Nat.ordCompl_pos r hEpos.ne')))
      · have hproj : ordProj[r] E ∣ D :=
          (hr.pow_dvd_iff_le_factorization hDpos.ne').mpr hv
        have hdiv : ordProj[r] E ∣ J - h := by
          simpa only [hgap] using Nat.dvd_sub (Nat.ordProj_dvd E r) hproj
        exact (from_gap hDE.le hdiv).trans (Nat.mul_le_mul_left J
          (Nat.le_mul_of_pos_left _ (Nat.ordCompl_pos r hDpos.ne')))
    rw [complement_eq_of_not_dvd hr hfree, complement_eq_of_not_dvd hr hJfree]
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left h upper_bound
  · have hupper : D ≤ ordCompl[r] D * ordCompl[r] E := by
      apply le_mul_complements_of_free hr hDpos hEpos
      by_cases hD' : r ∣ D
      · exact Or.inr ⟨fun hE' => upper ⟨hD', hE'⟩, hDE.le⟩
      · exact Or.inl ⟨hD', le_rfl⟩
    by_cases lower : r ∣ h ∧ r ∣ J
    · obtain ⟨hdvdh, hdvdJ⟩ := lower
      have hDfree : ¬ r ∣ D := by
        intro hdvdD
        have hsum' : r ∣ h + E := hsum ▸ Nat.dvd_add hdvdJ hdvdD
        exact no_four hdvdh hdvdJ hdvdD ((Nat.dvd_add_iff_right hdvdh).mpr hsum')
      have hEfree : ¬ r ∣ E := by
        intro hdvdE
        have hsum' : r ∣ J + D := hsum ▸ Nat.dvd_add hdvdh hdvdE
        exact hDfree ((Nat.dvd_add_iff_right hdvdJ).mpr hsum')
      rw [complement_eq_of_not_dvd hr hDfree, complement_eq_of_not_dvd hr hEfree]
      have hLowerPos : 0 < ordCompl[r] h * ordCompl[r] J :=
        Nat.mul_pos (Nat.ordCompl_pos r hh.ne') (Nat.ordCompl_pos r hJpos.ne')
      calc
        h * D ≤ E * D := Nat.mul_le_mul_right D (hD.trans hDE.le)
        _ ≤ (ordCompl[r] h * ordCompl[r] J) * (E * D) :=
          Nat.le_mul_of_pos_left _ hLowerPos
        _ = _ := by ac_rfl
    · have hlower : h ≤ ordCompl[r] h * ordCompl[r] J := by
        apply le_mul_complements_of_free hr hh hJpos
        by_cases h' : r ∣ h
        · exact Or.inr ⟨fun hJ' => lower ⟨h', hJ'⟩, hJ.le⟩
        · exact Or.inl ⟨h', le_rfl⟩
      simpa only [Nat.mul_assoc] using Nat.mul_le_mul hlower hupper

/-- If a power of `r` is stripped from `Q`, its remainder still bounds `h * D / 4`.
The power removed may be smaller than the full `r`-part of `Q`. -/
theorem lower_product_le_four_mul {h J D E Q r k y : ℕ}
    (hh : 0 < h) (hJ : h < J) (hD : h ≤ D) (hsum : h + E = J + D)
    (hprim : (h.gcd J).gcd (D.gcd E) = 1) (hprod : h * J * D * E = 4 * Q)
    (hr : r.Prime) (hpow : Q = r ^ k * y) : h * D ≤ 4 * y := by
  have hfactor : h * J * D * E = r ^ k * (4 * y) := by
    rw [hprod, hpow]
    ac_rfl
  calc
    h * D ≤ ordCompl[r] (h * J * D * E) := lower_product_le_complement hh hJ hD hsum hprim hr
    _ = ordCompl[r] (4 * y) := by rw [hfactor, Nat.ordCompl_self_pow_mul _ _ hr]
    _ ≤ 4 * y := Nat.ordCompl_le _ _

end OMA.S_mo_212985.PrimitiveCofactor

#print axioms OMA.S_mo_212985.PrimitiveCofactor.lower_product_le_four_mul
