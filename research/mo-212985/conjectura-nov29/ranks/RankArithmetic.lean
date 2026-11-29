import Mathlib

namespace OMA.S_mo_212985.RankArithmetic

/-- Squared sign test, with the two prime statistics provided as inputs. -/
def residual (m b count total : ℤ) : ℤ :=
  m^2 * (4*b*(b+1)-8*total+1) - (2*m+1)^2*(b-count)^2

def bracket (m b count total : ℤ) : Prop :=
  0 < residual m b count total ∧ residual m (b+1) count total < 0

theorem four_brackets :
    bracket 30 106072421227829 3393140843984 176980408461938983396511253 ∧
    bracket 31 287900583989534 8924252307411 1264066034965049960126180922 ∧
    bracket 32 781492690678474 23496381300781 9038598674190806900926679160 ∧
    bracket 33 2121512786766769 61924243740457 64697577860414529565713453018 := by
  norm_num [bracket, residual]

theorem cross_coefficient (a b c d : ℝ) :
    a*b+c*d-a*d-c*b=(a-c)*(b-d) := by ring

theorem mixed_difference (a b c K h j : ℝ) :
    let q := fun x => a*x^2+b*x+c
    q (K+h+j) - q (K+h) - q (K+j) + q K = 2*a*h*j := by
  dsimp
  ring

theorem logarithmic_correction (D : ℝ) :
    D/2+(D+1/4)/2+3/16-(D+1/2)^2 = -D^2+1/16 := by ring

#print axioms four_brackets
#print axioms cross_coefficient
#print axioms mixed_difference
#print axioms logarithmic_correction

end OMA.S_mo_212985.RankArithmetic
