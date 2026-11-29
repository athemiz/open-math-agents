import BaseDaProva
import Mathlib.Tactic

namespace OMA.S_mo_212985.AdjacentPrefixRatios

open Progress

/-- The two numerator prefixes interlace when divided by the two denominator prefixes. -/
theorem interlace {U Y p q : ℚ} (hq : 0 < q) (hp : 0 < p)
    (hu : q < U) (order : p * U < Y * q) :
    (Y - p) / U < Y / U ∧ Y / U < (Y - p) / (U - q) ∧
      (Y - p) / (U - q) < Y / (U - q) := by
  have hU : 0 < U := by linarith
  have hV : 0 < U - q := sub_pos.mpr hu
  refine ⟨(div_lt_div_iff_of_pos_right hU).mpr (by linarith), ?_,
    (div_lt_div_iff_of_pos_right hV).mpr (by linarith)⟩
  apply (div_lt_div_iff₀ hU hV).mpr
  nlinarith only [order]

/-- Exact total width of the interval containing the four ratios. -/
theorem width {U Y p q : ℚ} (hU : U ≠ 0) (hV : U - q ≠ 0) :
    Y / (U - q) - (Y - p) / U = Y * q / (U * (U - q)) + p / U := by
  field_simp; ring

/-- Rational separation applied to any two of the distinct ratios. -/
theorem denominator_product_gt {x y L H : ℚ} {a b : ℤ} {c d : ℕ}
    (hc : 0 < c) (hd : 0 < d) (hx : x = (a : ℚ) / c)
    (hy : y = (b : ℚ) / d) (hxy : x < y)
    (hL : L ≤ x) (hH : y ≤ H) (hwidth : (H - L) * (c : ℚ) * d < 1) : False := by
  have hC : (0 : ℚ) < c := by exact_mod_cast hc
  have hD : (0 : ℚ) < d := by exact_mod_cast hd
  have cross : (a : ℚ) * d < (b : ℚ) * c := by
    apply (div_lt_div_iff₀ hC hD).mp
    rwa [← hx, ← hy]
  have integer : a * (d : ℤ) < b * (c : ℤ) := by exact_mod_cast cross
  have integral_gap : 1 ≤ b * (c : ℤ) - a * (d : ℤ) := by omega
  have gap : (1 : ℚ) ≤ (b : ℚ) * c - (a : ℚ) * d := by exact_mod_cast integral_gap
  have rep : y - x = ((b : ℚ) * c - (a : ℚ) * d) / ((c : ℚ) * d) := by
    rw [hx, hy]
    field_simp
  have bounded : y - x ≤ H - L := by linarith
  rw [rep] at bounded
  have bound := (div_le_iff₀ (mul_pos hC hD)).mp bounded
  linarith only [bound, gap, show (H - L) * ((c : ℚ) * d) < 1 by
    simpa [mul_assoc] using hwidth]

private theorem exact_prime_step {p : ℕ} (hp : p.Prime) :
    primes (p : ℤ) = primes ((p - 1 : ℕ) : ℤ) + p := by
  have segment : Finset.Icc (2 : ℤ) (p : ℤ) =
      insert (p : ℤ) (Finset.Icc 2 ((p - 1 : ℕ) : ℤ)) := by
    have := hp.two_le
    ext z
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have absent : (p : ℤ) ∉ (Finset.Icc 2 ((p - 1 : ℕ) : ℤ)).filter
      (fun z => z.toNat.Prime) := by
    have := hp.two_le
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  unfold primes
  rw [segment, Finset.filter_insert]
  simp only [Int.toNat_natCast, hp, if_true, Finset.sum_insert absent, add_comm]

/-- Both predecessor substitutions in the ratio ordering use actual prime-prefix sums.
The size inequality is stated as a hypothesis to support effective and asymptotic bounds. -/
theorem genuine_interlacing {B q p : ℕ} (hq : q.Prime) (hp : p.Prime)
    (lower_plateau : primes (B : ℤ) = primes (q : ℤ))
    (hV : (q : ℤ) < primes (B : ℤ))
    (cross : (p : ℤ) * primes (B : ℤ) < primes (p : ℤ) * (q : ℤ)) :
    let U : ℚ := primes (B : ℤ)
    let V : ℚ := primes ((q - 1 : ℕ) : ℤ)
    let Y : ℚ := primes (p : ℤ)
    let W : ℚ := primes ((p - 1 : ℕ) : ℤ)
    W / U < Y / U ∧ Y / U < W / V ∧ W / V < Y / V := by
  have hupper : primes ((p - 1 : ℕ) : ℤ) = primes (p : ℤ) - p := by
    linarith only [exact_prime_step hp]
  have hlower : primes ((q - 1 : ℕ) : ℤ) = primes (B : ℤ) - q := by
    linarith only [exact_prime_step hq, lower_plateau]
  dsimp
  rw [hupper, hlower]
  push_cast
  apply interlace
  · exact_mod_cast hq.pos
  · exact_mod_cast hp.pos
  · exact_mod_cast hV
  · exact_mod_cast cross

/-- The change in the two triangular increments comes from the change in starting
index, regardless of the shared jump whose errors are measured. -/
theorem paired_jump_residual {r s d : ℕ} (hr : d ≤ r) (hs : d ≤ s) (w : ℤ) :
    (total (s - d : ℕ) - (total s + w)) -
      (total (r - d : ℕ) - (total r + w)) = -(d : ℤ) * ((s : ℤ) - r) := by
  have Hr := twice_total (r - d)
  have Hs := twice_total (s - d)
  rw [Int.natCast_sub hr] at Hr
  rw [Int.natCast_sub hs] at Hs
  rw [Int.natCast_sub hr, Int.natCast_sub hs]
  nlinarith only [Hr, Hs, twice_total r, twice_total s]

#print axioms interlace
#print axioms width
#print axioms denominator_product_gt
#print axioms genuine_interlacing
#print axioms paired_jump_residual

end OMA.S_mo_212985.AdjacentPrefixRatios
