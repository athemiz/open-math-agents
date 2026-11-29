import BaseDaProva

namespace OMA.S_mo_212985.FourBlocks

/-- The triangular polynomial on rational arguments. -/
def triangle (t : ℚ) : ℚ := t * (t + 1) / 2

private theorem cast_total {t : ℤ} (t0 : 0 ≤ t) : (Progress.total t : ℚ) = triangle (t : ℚ) := by
  have integer := Progress.twice_total t.toNat
  rw [Int.toNat_of_nonneg t0] at integer
  have rational : 2 * (Progress.total t : ℚ) = (t : ℚ) * ((t : ℚ) + 1) := by
    exact_mod_cast integer
  unfold triangle
  linarith only [rational]

private theorem mean_on_line {a b origin slope Ua Ub ea eb : ℚ} (ab : a < b)
    (pa : Ua = triangle (origin + slope * a) + ea)
    (pb : Ub = triangle (origin + slope * b) + eb) :
    (Ub - Ua) / (b - a) = slope * (2 * origin + 1) / 2 +
      slope ^ 2 * (a + b) / 2 + (eb - ea) / (b - a) := by
  rw [pa, pb]
  unfold triangle
  field_simp [ne_of_gt (sub_pos.mpr ab)]
  ring

/-- The common affine term cancels from the two secant means. -/
theorem mean_difference_identity {a b c d origin slope Ua Ub Uc Ud ea eb ec ed : ℚ}
    (ab : a < b) (cd : c < d)
    (pa : Ua = triangle (origin + slope * a) + ea)
    (pb : Ub = triangle (origin + slope * b) + eb)
    (pc : Uc = triangle (origin + slope * c) + ec)
    (pd : Ud = triangle (origin + slope * d) + ed) :
    (Ud - Uc) / (d - c) - (Ub - Ua) / (b - a) =
      slope ^ 2 * (c + d - a - b) / 2 + (ed - ec) / (d - c) - (eb - ea) / (b - a) := by
  rw [mean_on_line cd pc pd, mean_on_line ab pa pb]
  ring

private theorem error_quotient {length K D e f : ℚ} (K0 : 0 < K) (long : K ≤ length)
    (smallE : |e| ≤ D) (smallF : |f| ≤ D) : |(f - e) / length| ≤ 2 * D / K := by
  have len0 := K0.trans_le long
  have D0 := (abs_nonneg e).trans smallE
  have close : |f - e| ≤ 2 * D := by
    have tri : |f - e| ≤ |f| + |e| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le f (-e)
    linarith only [tri, smallE, smallF]
  rw [abs_div, abs_of_pos len0]
  calc
    _ ≤ (2 * D) / length := (div_le_div_iff_of_pos_right len0).mpr close
    _ ≤ _ := (div_le_div_iff₀ len0 K0).mpr (mul_le_mul_of_nonneg_left long (by linarith only [D0]))

theorem mean_difference_le {a b c d origin slope Ua Ub Uc Ud ea eb ec ed K D : ℚ}
    (K0 : 0 < K) (ab : K ≤ b - a) (cd : K ≤ d - c) (span : c + d - a - b ≤ 12 * K)
    (pa : Ua = triangle (origin + slope * a) + ea)
    (pb : Ub = triangle (origin + slope * b) + eb)
    (pc : Uc = triangle (origin + slope * c) + ec)
    (pd : Ud = triangle (origin + slope * d) + ed)
    (ea0 : |ea| ≤ D) (eb0 : |eb| ≤ D) (ec0 : |ec| ≤ D) (ed0 : |ed| ≤ D) :
    (Ud - Uc) / (d - c) - (Ub - Ua) / (b - a) ≤ 6 * K * slope ^ 2 + 4 * D / K := by
  have identity := mean_difference_identity (sub_pos.mp (K0.trans_le ab))
    (sub_pos.mp (K0.trans_le cd)) pa pb pc pd
  have right := (le_abs_self _).trans (error_quotient K0 cd ec0 ed0)
  have left := (neg_le_abs _).trans (error_quotient K0 ab ea0 eb0)
  have curvature := mul_le_mul_of_nonneg_left span (sq_nonneg slope)
  have errors : (ed - ec) / (d - c) - (eb - ea) / (b - a) ≤ 4 * D / K := by
    have twice : 2 * D / K + 2 * D / K = 4 * D / K := by ring
    linarith only [left, right, twice]
  linarith only [identity, curvature, errors]

/-- Exact rank geometry of the four blocks with left endpoints `i-4K`, `i-2K`, `i+K`, `i+3K`. -/
theorem block_geometry {i K a b c d : ℤ}
    (ha : i - 4 * K ≤ a ∧ a < i - 3 * K)
    (hb : i - 2 * K ≤ b ∧ b < i - K)
    (hc : i + K ≤ c ∧ c < i + 2 * K)
    (hd : i + 3 * K ≤ d ∧ d < i + 4 * K) :
    K < b - a ∧ K < d - c ∧ c + d - a - b ≤ 12 * K - 2 ∧ d - a ≤ 8 * K - 1 := by
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- The inequality for integer ranks and the official integer triangular prefix sums. -/
theorem integer_mean_difference_le {a b c d ta tb tc td Ua Ub Uc Ud ea eb ec ed K : ℤ}
    {origin slope D : ℚ}
    (K0 : 0 < K) (ab : K ≤ b - a) (cd : K ≤ d - c) (span : c + d - a - b ≤ 12 * K)
    (ta0 : 0 ≤ ta) (tb0 : 0 ≤ tb) (tc0 : 0 ≤ tc) (td0 : 0 ≤ td)
    (la : (ta : ℚ) = origin + slope * a) (lb : (tb : ℚ) = origin + slope * b)
    (lc : (tc : ℚ) = origin + slope * c) (ld : (td : ℚ) = origin + slope * d)
    (pa : Ua = Progress.total ta + ea) (pb : Ub = Progress.total tb + eb)
    (pc : Uc = Progress.total tc + ec) (pd : Ud = Progress.total td + ed)
    (ea0 : |(ea : ℚ)| ≤ D) (eb0 : |(eb : ℚ)| ≤ D) (ec0 : |(ec : ℚ)| ≤ D) (ed0 : |(ed : ℚ)| ≤ D) :
    ((Ud : ℚ) - Uc) / ((d : ℚ) - c) - ((Ub : ℚ) - Ua) / ((b : ℚ) - a) ≤
      6 * (K : ℚ) * slope ^ 2 + 4 * D / (K : ℚ) := by
  have hK : (0 : ℚ) < (K : ℚ) := by exact_mod_cast K0
  have hab : (K : ℚ) ≤ (b : ℚ) - a := by exact_mod_cast ab
  have hcd : (K : ℚ) ≤ (d : ℚ) - c := by exact_mod_cast cd
  have hspan : (c : ℚ) + d - a - b ≤ 12 * (K : ℚ) := by exact_mod_cast span
  have at_a : (Ua : ℚ) = (Progress.total ta : ℚ) + (ea : ℚ) := by exact_mod_cast pa
  have at_b : (Ub : ℚ) = (Progress.total tb : ℚ) + (eb : ℚ) := by exact_mod_cast pb
  have at_c : (Uc : ℚ) = (Progress.total tc : ℚ) + (ec : ℚ) := by exact_mod_cast pc
  have at_d : (Ud : ℚ) = (Progress.total td : ℚ) + (ed : ℚ) := by exact_mod_cast pd
  rw [cast_total ta0, la] at at_a
  rw [cast_total tb0, lb] at at_b
  rw [cast_total tc0, lc] at at_c
  rw [cast_total td0, ld] at at_d
  exact mean_difference_le hK hab hcd hspan at_a at_b at_c at_d ea0 eb0 ec0 ed0

/-- Bounds on all summands of the early and late prime blocks imply a gap between the means. -/
theorem mean_gap_lower_bound {Ua Ub Uc Ud a b c d p q : ℚ}
    (ab : a < b) (cd : c < d)
    (early : Ub - Ua ≤ p * (b - a)) (late : q * (d - c) ≤ Ud - Uc) :
    q - p ≤ (Ud - Uc) / (d - c) - (Ub - Ua) / (b - a) := by
  have earlyMean := (div_le_iff₀ (sub_pos.mpr ab)).mpr early
  have lateMean := (le_div_iff₀ (sub_pos.mpr cd)).mpr late
  linarith only [earlyMean, lateMean]

/-- The genuine gap contradicts all four near hits on one rational line. -/
theorem four_blocks_excluded {i K a b c d ta tb tc td Ua Ub Uc Ud ea eb ec ed : ℤ}
    {origin slope D G : ℚ}
    (K0 : 0 < K)
    (ha : i - 4 * K ≤ a ∧ a < i - 3 * K) (hb : i - 2 * K ≤ b ∧ b < i - K)
    (hc : i + K ≤ c ∧ c < i + 2 * K) (hd : i + 3 * K ≤ d ∧ d < i + 4 * K)
    (ta0 : 0 ≤ ta) (tb0 : 0 ≤ tb) (tc0 : 0 ≤ tc) (td0 : 0 ≤ td)
    (la : (ta : ℚ) = origin + slope * a) (lb : (tb : ℚ) = origin + slope * b)
    (lc : (tc : ℚ) = origin + slope * c) (ld : (td : ℚ) = origin + slope * d)
    (pa : Ua = Progress.total ta + ea) (pb : Ub = Progress.total tb + eb)
    (pc : Uc = Progress.total tc + ec) (pd : Ud = Progress.total td + ed)
    (ea0 : |(ea : ℚ)| ≤ D) (eb0 : |(eb : ℚ)| ≤ D) (ec0 : |(ec : ℚ)| ≤ D) (ed0 : |(ed : ℚ)| ≤ D)
    (gap : G ≤ ((Ud : ℚ) - Uc) / ((d : ℚ) - c) - ((Ub : ℚ) - Ua) / ((b : ℚ) - a))
    (separated : 6 * (K : ℚ) * slope ^ 2 + 4 * D / (K : ℚ) < G) : False := by
  obtain ⟨ab, cd, span, _⟩ := block_geometry ha hb hc hd
  have bound := integer_mean_difference_le K0 ab.le cd.le (by omega) ta0 tb0 tc0 td0
    la lb lc ld pa pb pc pd ea0 eb0 ec0 ed0
  exact (not_lt_of_ge (gap.trans bound)) separated

/-- Positive denominators bounded by `8K` give the reciprocal-square separation. -/
theorem slope_separation {m n r s K : ℤ} (r0 : 0 < r) (s0 : 0 < s)
    (rK : r ≤ 8 * K) (sK : s ≤ 8 * K) (distinct : (m : ℚ) / r ≠ (n : ℚ) / s) :
    1 / (8 * (K : ℚ)) ^ 2 ≤ |(m : ℚ) / r - (n : ℚ) / s| := by
  have rpos : (0 : ℚ) < (r : ℚ) := by exact_mod_cast r0
  have spos : (0 : ℚ) < (s : ℚ) := by exact_mod_cast s0
  have numerator : m * s - n * r ≠ 0 := by
    intro zero
    apply distinct
    apply (div_eq_div_iff rpos.ne' spos.ne').mpr
    exact_mod_cast sub_eq_zero.mp zero
  have one : (1 : ℚ) ≤ |((m * s - n * r : ℤ) : ℚ)| := by
    have integral : (1 : ℤ) ≤ |m * s - n * r| := by
      have := abs_pos.mpr numerator
      omega
    exact_mod_cast integral
  have identity : (m : ℚ) / r - (n : ℚ) / s = ((m * s - n * r : ℤ) : ℚ) / ((r : ℚ) * s) := by
    push_cast
    field_simp [rpos.ne', spos.ne']
  have denom0 := mul_pos rpos spos
  have rmax : (r : ℚ) ≤ 8 * (K : ℚ) := by exact_mod_cast rK
  have smax : (s : ℚ) ≤ 8 * (K : ℚ) := by exact_mod_cast sK
  have cap0 : (0 : ℚ) < 8 * (K : ℚ) := rpos.trans_le rmax
  have denom : (r : ℚ) * s ≤ (8 * (K : ℚ)) ^ 2 := by
    rw [pow_two]
    exact mul_le_mul rmax smax spos.le cap0.le
  rw [identity, abs_div, abs_of_pos denom0]
  calc
    _ ≤ 1 / ((r : ℚ) * s) := (div_le_div_iff₀ (sq_pos_of_pos cap0) denom0).mpr (by simpa using denom)
    _ ≤ _ := (div_le_div_iff_of_pos_right denom0).mpr one

theorem slopes_eq_if_close {m n r s K : ℤ} {center error : ℚ}
    (r0 : 0 < r) (s0 : 0 < s) (rK : r ≤ 8 * K) (sK : s ≤ 8 * K)
    (near_m : |(m : ℚ) / r - center| ≤ error) (near_n : |(n : ℚ) / s - center| ≤ error)
    (small : 2 * error < 1 / (8 * (K : ℚ)) ^ 2) : (m : ℚ) / r = (n : ℚ) / s := by
  by_contra distinct
  have apart := slope_separation r0 s0 rK sK distinct
  have near : |(m : ℚ) / r - (n : ℚ) / s| ≤ 2 * error := by
    have tri := abs_sub_le ((m : ℚ) / r) center ((n : ℚ) / s)
    rw [abs_sub_comm center] at tri
    linarith only [tri, near_m, near_n]
  exact (not_lt_of_ge (apart.trans near)) small

#print axioms mean_difference_identity
#print axioms mean_difference_le
#print axioms block_geometry
#print axioms integer_mean_difference_le
#print axioms mean_gap_lower_bound
#print axioms four_blocks_excluded
#print axioms slope_separation
#print axioms slopes_eq_if_close

end OMA.S_mo_212985.FourBlocks
