import SomaNumericaDiretaDoQuarto
import OraculoCertificadoDoQuarto

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace OMA.S_mo_212985.FourthRough


theorem sifted : LegendreSieve.S 1343338849 1104 = 72398750852640833 := by
  have eq := RoughRecursion.eval_correct oracle 1096 (1104*1104) (by decide)
    (fun x _ => oracle_correct x) 1343338849
  rw [← levels_eq] at eq
  exact eq.symm.trans computed

#print axioms sifted

end OMA.S_mo_212985.FourthRough
