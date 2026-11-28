import JanelaMistaNoEncontro

namespace OMA.S_mo_212985.TwoIndexWindow

open Progress

/-- Align the count of primes at the displaced cutoff with the original cutoff. -/
def aligned (B b : ℕ) : ℕ :=
  B - (Nat.primesLE B).card + (Nat.primesLE b).card

noncomputable def surplus (B b : ℕ) : ℤ :=
  primes (b : ℤ) - primes (B : ℤ) - total (aligned B b : ℤ) + total (B : ℤ)

noncomputable def defect (B b t x : ℕ) : ℤ :=
  surplus B b - (others (B : ℤ) - total (t : ℤ)) -
    ((x : ℤ) - t) * ((aligned B b : ℤ) - t)

/-- Exact residual after changing both the triangular index and the prime cutoff. -/
theorem mixed_residual {B b t x N : ℕ} (shift : N + t = aligned B b + x) :
    total (x : ℤ) + primes (b : ℤ) - total (N : ℤ) = defect B b t x := by
  have hn : (N : ℤ) + t = (aligned B b : ℤ) + x := by exact_mod_cast shift
  have hn' : (N : ℤ) = (aligned B b : ℤ) + x - t := by omega
  have htN := twice_total N
  rw [hn'] at htN
  unfold defect surplus
  rw [hn']
  nlinarith only [htN, twice_total x, twice_total t, twice_total (aligned B b),
    partition (B : ℤ)]

private theorem only_index {w N : ℕ} {r : ℤ}
    (lo : -(N : ℤ) < r) (hi : r < (N : ℤ) + 1)
    (eq : total (w : ℤ) - total (N : ℤ) = r) : w = N := by
  rcases lt_trichotomy (w : ℤ) (N : ℤ) with h | h | h
  · have h₁ : 0 ≤ (N : ℤ) - w - 1 := by omega
    have h₂ : 0 ≤ (N : ℤ) + w := by positivity
    nlinarith only [mul_nonneg h₁ h₂, twice_total w, twice_total N, eq, lo]
  · exact_mod_cast h
  · have h₁ : 0 ≤ (w : ℤ) - N - 1 := by omega
    have h₂ : 0 ≤ (w : ℤ) + N + 2 := by positivity
    nlinarith only [mul_nonneg h₁ h₂, twice_total w, twice_total N, eq, hi]

/-- In the central gap a mixed value is triangular precisely when the signed
    residual vanishes. The index is then prescribed, including for a lower move. -/
theorem mixed_triangle_iff {B b t x N w : ℕ} (shift : N + t = aligned B b + x)
    (lo : -(N : ℤ) < defect B b t x) (hi : defect B b t x < (N : ℤ) + 1) :
    total (x : ℤ) + primes (b : ℤ) = total (w : ℤ) ↔
      w = N ∧ surplus B b - (others (B : ℤ) - total (t : ℤ)) =
        ((x : ℤ) - t) * ((aligned B b : ℤ) - t) := by
  have eq := mixed_residual shift
  constructor
  · intro hit
    rw [hit] at eq
    have idx := only_index lo hi eq
    subst w
    unfold defect at eq
    exact ⟨rfl, by omega⟩
  · rintro ⟨rfl, hc⟩
    unfold defect at eq
    omega

#print axioms mixed_residual
#print axioms mixed_triangle_iff

/-- From an exact anchor the sole possible triangular input in this range
    is the original triangular value, even when the lower cutoff changes. -/
theorem no_nonzero_shift {B b t x N w : ℕ} (shift : N + t = aligned B b + x)
    (anchor : others (B : ℤ) = total (t : ℤ)) (ks : 0 ≤ surplus B b)
    (small : surplus B b < (aligned B b : ℤ) - t)
    (lo : -(N : ℤ) < defect B b t x) (hi : defect B b t x < (N : ℤ) + 1)
    (hit : total (x : ℤ) + primes (b : ℤ) = total (w : ℤ)) : x = t := by
  have eq := ((mixed_triangle_iff shift lo hi).mp hit).2
  rw [anchor, sub_self, sub_zero] at eq
  have pos : 0 < (aligned B b : ℤ) - t := by omega
  rcases lt_trichotomy (x : ℤ) (t : ℤ) with below | same | above
  · have neg := mul_neg_of_neg_of_pos (sub_neg.mpr below) pos
    omega
  · exact_mod_cast same
  · have inc : 0 ≤ (x : ℤ) - t - 1 := by omega
    nlinarith only [mul_nonneg inc pos.le, eq, small]

#print axioms no_nonzero_shift

/-- Keep the neighboring triangular level explicit when the central gap
    condition fails. For a fixed cutoff and level the equation is linear in x. -/
theorem mixed_level_iff {B b t x N w : ℕ} {j : ℤ}
    (shift : N + t = aligned B b + x) (level : (w : ℤ) = N + j) :
    total (x : ℤ) + primes (b : ℤ) = total (w : ℤ) ↔
      2 * (surplus B b - (others (B : ℤ) - total (t : ℤ))) -
          2 * j * (aligned B b : ℤ) - j * (j + 1) =
        2 * ((x : ℤ) - t) * ((aligned B b : ℤ) - t + j) := by
  have residual := mixed_residual shift
  unfold defect at residual
  have n_eq : (N : ℤ) = (aligned B b : ℤ) + x - t := by
    have hh : (N : ℤ) + t = (aligned B b : ℤ) + x := by exact_mod_cast shift
    omega
  have delta : 2 * (total (w : ℤ) - total (N : ℤ)) =
      2 * j * ((aligned B b : ℤ) + x - t) + j * (j + 1) := by
    rw [mul_sub, twice_total, twice_total, level, n_eq]
    ring
  constructor <;> intro h <;> nlinarith only [h, residual, delta]

#print axioms mixed_level_iff

/-- Exact integer part of the explicit rectangle. The analytic estimate for
    B-t and the weighted sieve estimate for the surplus are supplied separately. -/
theorem effective_rectangle {B b t x w : ℕ}
    (anchor : others (B : ℤ) = total (t : ℤ)) (large : 36000000000000 ≤ (B : ℤ))
    (slo : 562500000000 ≤ (B : ℤ) - t) (shi : 60 * ((B : ℤ) - t) < B)
    (mlo : (B : ℤ) - 2300000 ≤ aligned B b) (mhi : (aligned B b : ℤ) ≤ B + (2300000 : ℤ))
    (klo : 0 ≤ surplus B b) (khi : surplus B b ≤ 550162512000)
    (xlo : (t : ℤ) - 59 ≤ x) (xhi : (x : ℤ) ≤ t + (59 : ℤ))
    (hit : total (x : ℤ) + primes (b : ℤ) = total (w : ℤ)) : x = t := by
  let N := aligned B b + x - t
  have shift : N + t = aligned B b + x := by dsimp [N]; omega
  have nz : (N : ℤ) + t = (aligned B b : ℤ) + x := by exact_mod_cast shift
  have gpos : 0 ≤ (aligned B b : ℤ) - t := by omega
  have pLo := mul_nonneg (show 0 ≤ (x : ℤ) - t + 59 by omega) gpos
  have pHi := mul_nonneg (show 0 ≤ 59 - ((x : ℤ) - t) by omega) gpos
  have lower : -(N : ℤ) < defect B b t x := by
    unfold defect
    rw [anchor, sub_self, sub_zero]
    nlinarith only [pHi, shi, mhi, mlo, nz, xlo, large, klo]
  have upper : defect B b t x < (N : ℤ) + 1 := by
    unfold defect
    rw [anchor, sub_self, sub_zero]
    nlinarith only [pLo, shi, mhi, mlo, nz, xlo, large, khi]
  exact no_nonzero_shift shift anchor klo (by omega) lower upper hit

#print axioms effective_rectangle

end OMA.S_mo_212985.TwoIndexWindow
