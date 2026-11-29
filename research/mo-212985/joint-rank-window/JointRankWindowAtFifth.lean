import JointRankWindowCore
import LocalPrimeMasses
import CertificadoAposQuinto

namespace OMA.S_mo_212985.JointRankWindow

open Progress NonprimeWindow LowerFactors.Range

set_option maxRecDepth 160000
set_option maxHeartbeats 0

private def fifthUp : ℕ → Bool := jointUp 419791181 408795555 1865955979 131072 83556903381372525
private def fifthDown : ℕ → Bool := jointDown 419791181 408795555 1865955979 131072 83556903381372525

theorem fifth_up_clear : clearBefore fifthUp 5574 = true := by decide
theorem fifth_down_clear : clearBefore fifthDown 3742 = true := by decide

/-- These are the first displacements that pass both tests in each direction. -/
theorem fifth_boundary_admitted : fifthDown 3742 = true ∧ fifthUp 5574 = true := by decide

theorem empty_joint_window_at_fifth {x : ℤ}
    (lo : 83555373392309391 < x) (hi : x < 83559181740237885) :
    x ∉ integerSums ∩ nonprimeSums ∩ primeSums := by
  have skipped : total (408795555 : ℤ) ∉ primeSums := by
    rw [AfterFifth.fifth_triangle]
    exact AfterFifth.fifth_skipped
  have composite : ¬ (419791181 : ℕ).Prime :=
    Nat.not_prime_mul (a := 31) (b := 13541651) (by decide) (by decide)
  exact no_hits_of_mass_bounds (down := 3742) (up := 5574) (R := 131072)
    (leftMass := 9329124535000) (rightMass := 9329779895000)
    (by decide) (by decide) (by decide) composite Fifth.fifth_lower_eq skipped
    (by decide) (by decide) (by decide) (by decide) AfterFifth.fifth_prime_sum
    LocalPrimeMasses.fifth_mass_bounds.1 LocalPrimeMasses.fifth_mass_bounds.2
    (by decide) (by decide) fifth_up_clear fifth_down_clear lo hi

theorem singleton_through_joint_fifth_window :
    (integerSums ∩ nonprimeSums ∩ primeSums) ∩ Set.Iic (83559181740237884 : ℤ) = {28} := by
  ext x
  constructor
  · rintro ⟨hit, hi⟩
    change x ≤ 83559181740237884 at hi
    by_cases old : x ≤ 83556903507072345
    · have covered : x ∈ (integerSums ∩ nonprimeSums ∩ primeSums) ∩ Set.Iic (83556903507072345 : ℤ) :=
        ⟨hit, old⟩
      rwa [FifthBoundary.singleton_through_fifth] at covered
    · exact False.elim (empty_joint_window_at_fifth (by omega) (by omega) hit)
  · intro h
    obtain rfl := Set.mem_singleton_iff.mp h
    exact ⟨witness, by decide⟩

#print axioms fifth_boundary_admitted
#print axioms empty_joint_window_at_fifth
#print axioms singleton_through_joint_fifth_window

end OMA.S_mo_212985.JointRankWindow
