import SixthEndpoint
import WindowTransferCore

namespace OMA.S_mo_212985.NonprimeWindow

open Progress

set_option maxRecDepth 32000
set_option maxHeartbeats 0

private theorem sixth_up : clearBefore (possibleUp 663430730 646460121) 2111 = true := by decide
private theorem sixth_down : clearBefore (possibleDown 663430730 646460121) 1251 = true := by decide

theorem empty_window_at_sixth {x : ℤ}
    (lo : 208954535624067886 ≤ x) (hi : x ≤ 208956709024442027) :
    x ∉ integerSums ∩ nonprimeSums ∩ primeSums := by
  have left := twice_total 646458870
  have right := twice_total 646462232
  norm_num at left right
  have skipped : total (646460121 : ℤ) ∉ primeSums := by
    rw [← LowerSixthEndpoint.lower_eq, LowerSixthEndpoint.lower_value]
    exact LowerSixthEndpoint.sixth_endpoint.2
  exact no_hits_in_window (down := 1251) (up := 2111) (by decide) (by decide) (by decide)
    LowerSixthEndpoint.not_prime LowerSixthEndpoint.lower_eq skipped (by decide) (by decide)
    (clearBefore_sound sixth_up) (clearBefore_sound sixth_down)
    (by norm_num; omega) (by norm_num; omega)

#print axioms empty_window_at_sixth

end OMA.S_mo_212985.NonprimeWindow
