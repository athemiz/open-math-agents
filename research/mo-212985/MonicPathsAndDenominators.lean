import DistinctQuarticDenominators
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RingTheory.Valuation.LocalSubring

namespace OMA.S_mo_212985.DiscriminantSupport

open Polynomial

/-- An integer polynomial in two variables, monic in the second, vanishes at the pair. -/
def MonicRelation {K : Type*} [CommRing K] (x y : K) : Prop :=
  ∃ F : Polynomial (Polynomial ℤ), F.Monic ∧
    F.eval₂ (eval₂RingHom (Int.castRingHom K) x) y = 0

/-- The points of a path can lie in an extension even if its endpoints are rational. -/
abbrev MonicPath {K : Type*} [CommRing K] (x y : K) : Prop :=
  Relation.ReflTransGen (fun u v : K => MonicRelation u v ∧ MonicRelation v u) x y

private theorem transfer {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]
    {x y : K} (hx : IsIntegral R x) (edge : MonicRelation x y) : IsIntegral R y := by
  obtain ⟨F, monic, root⟩ := edge
  let S := integralClosure R K
  let lift : Polynomial ℤ →+* S := eval₂RingHom (Int.castRingHom S) ⟨x, hx⟩
  have comp : (algebraMap S K).comp lift = eval₂RingHom (Int.castRingHom K) x := by
    ext <;> simp [lift, S]
  apply isIntegral_trans (A := S) y
  refine ⟨F.map lift, monic.map _, ?_⟩
  change (F.map lift).eval₂ (algebraMap S K) y = 0
  rwa [eval₂_map, comp]

private theorem path_integral {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]
    {x y : K} (path : MonicPath x y) : IsIntegral R x ↔ IsIntegral R y := by
  induction path with
  | refl => exact Iff.rfl
  | tail _ edge ih => exact ih.trans ⟨fun h => transfer h edge.1, fun h => transfer h edge.2⟩

/-- A path of bidirectionally monic relations over an arbitrary extension of Q
preserves the prime divisors of reduced denominators at its rational endpoints. -/
theorem denominator_primes_eq_of_monic_path {K : Type*} [Field K] [Algebra ℚ K]
    {x y : ℚ} (path : MonicPath (algebraMap ℚ K x) (algebraMap ℚ K y)) :
    denominatorPrimes x = denominatorPrimes y := by
  ext p
  by_cases prime : p.Prime
  · let : Fact p.Prime := ⟨prime⟩
    let V := (Rat.padicValuation p).valuationSubring
    let : Algebra V K := ((algebraMap ℚ K).comp (algebraMap V ℚ)).toAlgebra
    let : IsScalarTower V ℚ K := IsScalarTower.of_algebraMap_eq' rfl
    have integral (z : ℚ) : IsIntegral V (algebraMap ℚ K z) ↔ ¬p ∣ z.den := by
      rw [isIntegral_algebraMap_iff (algebraMap ℚ K).injective,
        IsIntegrallyClosed.isIntegral_iff]
      change (∃ v : V, (v : ℚ) = z) ↔ ¬p ∣ z.den
      rw [← Rat.padicValuation_le_one_iff]
      exact ⟨fun ⟨v, h⟩ => h ▸ v.property, fun h => ⟨⟨z, h⟩, rfl⟩⟩
    have eq := (integral x).symm.trans ((path_integral (R := V) path).trans (integral y))
    simp only [denominatorPrimes, Set.mem_ofPred_eq, prime, true_and]
    tauto
  · simp [denominatorPrimes, prime]

#print axioms denominator_primes_eq_of_monic_path

end OMA.S_mo_212985.DiscriminantSupport
