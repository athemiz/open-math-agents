import JointRankWindowAtSixthCore
import SixthUpper

namespace OMA.S_mo_212985.JointRankWindow

open Progress LowerFactors.Range.AfterSixth

theorem empty_joint_window_at_sixth {x : ℤ}
    (lo : 208952943398903028 < x) (hi : x < 208957896577250415) :
    x ∉ integerSums ∩ nonprimeSums ∩ primeSums := by
  have skipped : total (646460121 : ℤ) ∉ primeSums := by
    rw [sixth_triangle]
    exact sixth_skipped
  exact empty_joint_window_at_sixth_of_upper sixth_prime_sum skipped lo hi

#print axioms empty_joint_window_at_sixth

end OMA.S_mo_212985.JointRankWindow
