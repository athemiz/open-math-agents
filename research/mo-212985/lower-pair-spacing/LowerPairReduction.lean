import PrimeJumpAtLowerPair
import CertificadoAposQuinto

namespace OMA.S_mo_212985.LowerPairSpacing

open Progress FourthMeissel

/-- An exclusion using only the two actual quantities at the upper endpoint. -/
def excludesUpperTriangles : Prop :=
  ∀ t b p : ℕ, 400000000 ≤ b → ¬ b.Prime → p.Prime →
    total (t : ℤ) = others (b : ℤ) → primes (p : ℤ) - p < total (t : ℤ) →
    total (t : ℤ) ≤ primes (p : ℤ) →
    ¬ ∃ a c : ℕ, total (a : ℤ) = primes (p : ℤ) ∧
      total (c : ℤ) = primes (p : ℤ) + primes (b : ℤ)

theorem original_iff_excludes_upper_triangles :
    integerSums ∩ nonprimeSums ∩ primeSums = {28} ↔ excludesUpperTriangles := by
  constructor
  · intro official t b p large nonprime prime joint below above two
    have hit := (two_triangles_at_top_iff large joint below above).mp two
    have factor : ((b : ℤ)-t)*(b+t+1) = 2*primes (b : ℤ) := by
      nlinarith only [joint, partition (b : ℤ), twice_total b, twice_total t]
    have sq : (2*(t : ℤ)+1)^2 = 8*primes (p : ℤ)+1 := by
      nlinarith only [hit, twice_total t]
    have seven := criterion.mp official t b p nonprime prime factor sq
    have root := (genuine_scales large joint below).2.2.2.1
    have big : (400000000 : ℝ) ≤ b := by exact_mod_cast large
    rw [seven] at root
    norm_num at root
    linarith
  · intro excl
    apply criterion.mpr
    intro t b p nonprime prime factor square
    have joint : total (t : ℤ) = others (b : ℤ) := by
      nlinarith only [partition (b : ℤ), twice_total b, twice_total t, factor]
    have top : primes (p : ℤ) = total (t : ℤ) := by
      nlinarith only [twice_total t, square]
    by_cases large : 400000000 ≤ b
    · have positive : (0 : ℤ) < p := by exact_mod_cast prime.pos
      have below : primes (p : ℤ) - p < total (t : ℤ) := by omega
      exact False.elim (excl t b p large nonprime prime joint below top.ge
        ((two_triangles_at_top_iff large joint below top.ge).mpr top))
    · have bmax : (b : ℤ) ≤ 400000000 := by omega
      have prod := mul_le_mul bmax (show (b : ℤ)+1 ≤ 400000001 by omega)
        (by positivity : (0 : ℤ) ≤ b + 1) (by decide : (0 : ℤ) ≤ 400000000)
      have nonneg : 0 ≤ primes (b : ℤ) := by rw [← cast_primePrefix]; positivity
      have value : total (t : ℤ) ≤ 83556903507072345 := by
        linarith only [prod, joint, partition (b : ℤ), twice_total b, nonneg]
      have member : total (t : ℤ) ∈ (integerSums ∩ nonprimeSums ∩ primeSums) ∩
          Set.Iic (83556903507072345 : ℤ) :=
        ⟨⟨⟨⟨t, rfl⟩, ⟨b, by simpa using nonprime, joint⟩⟩, ⟨p, by simpa using prime, top.symm⟩⟩, value⟩
      rw [LowerFactors.Range.FifthBoundary.singleton_through_fifth, Set.mem_singleton_iff] at member
      have tri := twice_total t
      have z : (t : ℤ) = 7 := by
        by_contra wrong
        rcases lt_or_gt_of_ne wrong with small | large'
        · have bound := mul_le_mul (show (t : ℤ) ≤ 6 by omega) (show (t : ℤ)+1 ≤ 7 by omega)
            (by positivity : (0 : ℤ) ≤ t + 1) (by decide : (0 : ℤ) ≤ 6)
          linarith only [tri, member, bound]
        · have bound := mul_le_mul (show (8 : ℤ) ≤ t by omega) (show (9 : ℤ) ≤ t+1 by omega)
            (by decide : (0 : ℤ) ≤ 9) (Int.natCast_nonneg t)
          linarith only [tri, member, bound]
      exact_mod_cast z

#print axioms original_iff_excludes_upper_triangles

end OMA.S_mo_212985.LowerPairSpacing
