import CertificadoAposQuinto
import WindowTransferCore

namespace OMA.S_mo_212985.NonprimeWindow

open Progress LowerFactors.Range

set_option maxRecDepth 32000
set_option maxHeartbeats 0

private theorem fifth_up : clearBefore (possibleUp 419791181 408795555) 1298 = true := by decide
private theorem fifth_down : clearBefore (possibleDown 419791181 408795555) 1069 = true := by decide

theorem empty_window_at_fifth {x : ℤ}
    (lo : 83556466096399342 ≤ x) (hi : x ≤ 83557433715750230) :
    x ∉ integerSums ∩ nonprimeSums ∩ primeSums := by
  have central := twice_total 408795555
  have left := twice_total 408794486
  have right := twice_total 408796853
  norm_num at central left right
  have skipped : total (408795555 : ℤ) ∉ primeSums := by
    rw [show total (408795555 : ℤ) = 83556903098276790 by omega]
    exact AfterFifth.fifth_skipped
  have composite : ¬ (419791181 : ℕ).Prime :=
    Nat.not_prime_mul (a := 31) (b := 13541651) (by decide) (by decide)
  exact no_hits_in_window (down := 1069) (up := 1298) (by decide) (by decide) (by decide)
    composite Fifth.fifth_lower_eq skipped (by decide) (by decide)
    (clearBefore_sound fifth_up) (clearBefore_sound fifth_down)
    (by norm_num; omega) (by norm_num; omega)

theorem singleton_through_fifth_window :
    (integerSums ∩ nonprimeSums ∩ primeSums) ∩ Set.Iic (83557433715750230 : ℤ) = {28} := by
  ext x
  constructor
  · rintro ⟨hit, hi⟩
    change x ≤ 83557433715750230 at hi
    by_cases old : x ≤ 83556903507072345
    · have covered : x ∈ (integerSums ∩ nonprimeSums ∩ primeSums) ∩ Set.Iic (83556903507072345 : ℤ) :=
        ⟨hit, old⟩
      rwa [FifthBoundary.singleton_through_fifth] at covered
    · exact False.elim (empty_window_at_fifth (by omega) hi hit)
  · rintro h
    obtain rfl := Set.mem_singleton_iff.mp h
    exact ⟨witness, by decide⟩

#print axioms empty_window_at_fifth
#print axioms singleton_through_fifth_window

end OMA.S_mo_212985.NonprimeWindow
