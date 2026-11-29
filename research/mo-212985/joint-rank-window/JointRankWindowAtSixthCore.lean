import JointRankWindowCore
import LocalPrimeMasses
import LowerSixthEndpoint

namespace OMA.S_mo_212985.JointRankWindow

open Progress NonprimeWindow

set_option maxRecDepth 160000
set_option maxHeartbeats 0

private def sixthUp : ℕ → Bool := jointUp 663430730 646460121 2983842709 131072 208955345334060646
private def sixthDown : ℕ → Bool := jointDown 663430730 646460121 2983842709 131072 208955345334060646

theorem sixth_up_clear : clearBefore sixthUp 3948 = true := by decide
theorem sixth_down_clear : clearBefore sixthDown 3714 = true := by decide

/-- These are the first displacements that pass both tests in each direction. -/
theorem sixth_boundary_admitted : sixthDown 3714 = true ∧ sixthUp 3948 = true := by decide

theorem empty_joint_window_at_sixth_of_upper
    (center : primes (2983842709 : ℤ) = 208955345334060646)
    (skipped : total (646460121 : ℤ) ∉ primeSums) {x : ℤ}
    (lo : 208952943398903028 < x) (hi : x < 208957896577250415) :
    x ∉ integerSums ∩ nonprimeSums ∩ primeSums :=
  no_hits_of_mass_bounds (down := 3714) (up := 3948) (R := 131072)
    (leftMass := 14918558185000) (rightMass := 14919213545000)
    (by decide) (by decide) (by decide) LowerSixthEndpoint.not_prime
    LowerSixthEndpoint.lower_eq skipped (by decide) (by decide) (by decide) (by decide) center
    LocalPrimeMasses.sixth_mass_bounds.1 LocalPrimeMasses.sixth_mass_bounds.2
    (by decide) (by decide) sixth_up_clear sixth_down_clear lo hi

#print axioms sixth_boundary_admitted
#print axioms empty_joint_window_at_sixth_of_upper

end OMA.S_mo_212985.JointRankWindow
