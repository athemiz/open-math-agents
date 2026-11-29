import Mathlib

namespace OMA.S_mo_212985.RankIntervals

/-- A ceiling for the nonprime mass at a prime rank bounds the ratio
at all earlier intersections, provided the two normalized masses are ordered. -/
theorem below_ceiling {u v U V i j I J : ℝ}
    (hv : 0 < v) (hV : 0 < V) (hi : 0 < i) (hI : 0 < I)
    (hn : 0 ≤ u) (hu : u ≤ U) (hl : V ≤ v)
    (hit : i * u = j * v) (ceiling : I * U < J * V) :
    j/i < J/I := by
  have hratio : j/i = u/v := (div_eq_div_iff hi.ne' hv.ne').2 (by linarith)
  rw [hratio]
  calc u/v ≤ u/V := div_le_div_of_nonneg_left hn hV hl
       _ ≤ U/V := div_le_div_of_nonneg_right hu hV.le
       _ < J/I := (div_lt_div_iff₀ hV hI).2 (by linarith)

/-- The floor for the nonprime mass bounds ratios at later intersections. -/
theorem above_floor {u v U V i j I J : ℝ}
    (hv : 0 < v) (hV : 0 < V) (hi : 0 < i) (hI : 0 < I)
    (hn : 0 ≤ U) (hu : U ≤ u) (hl : v ≤ V)
    (hit : i * u = j * v) (floor : J * V < I * U) :
    J/I < j/i := by
  have hratio : j/i = u/v := (div_eq_div_iff hi.ne' hv.ne').2 (by linarith)
  rw [hratio]
  calc J/I < U/V := (div_lt_div_iff₀ hI hV).2 (by linarith)
       _ ≤ U/v := div_le_div_of_nonneg_left hn hv hl
       _ ≤ u/v := div_le_div_of_nonneg_right hu hv.le

/-- The two estimates on the sums removed when going back to K and J suffice
to compare the genuine masses there. No estimate of the earlier sums is needed. -/
theorem guard_mass {p c p₀ c₀ i k j l q B : ℤ}
    (primes : (i-k)*q ≤ p₀-p) (others : c₀-c ≤ (j-l)*B)
    (test : p₀-c₀-(i-k)*q+(j-l)*B < 0) : p < c := by omega

/-- A lower bound for i turns a closed interval missing j/i into a lower
bound for the integer deviation b*j-a*i. -/
theorem deviation {a b j i k δ H : ℝ}
    (hb : 0 < b) (hi : 0 < i) (hk : k ≤ i) (hd : 0 ≤ δ)
    (hH : H ≤ b*k*δ) (gap : δ < |j/i - a/b|) :
    H < |b*j-a*i| := by
  have heq : (j/i-a/b)*(b*i) = b*j-a*i := by field_simp
  have habs := congrArg abs heq
  rw [abs_mul, abs_of_pos (mul_pos hb hi)] at habs
  rw [← habs]
  calc H ≤ b*k*δ := hH
       _ ≤ b*i*δ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk hb.le) hd
       _ = δ*(b*i) := by ring
       _ < |j/i-a/b| * (b*i) := mul_lt_mul_of_pos_right gap (mul_pos hb hi)

#print axioms below_ceiling
#print axioms above_floor
#print axioms guard_mass
#print axioms deviation

end OMA.S_mo_212985.RankIntervals
