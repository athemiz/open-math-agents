import FastRoughWheel
import OraculoRoteadoDoQuarto
import OraculoCertificadoDoQuarto
import FourthPrimeOracle

namespace OMA.S_mo_212985.FifthRough

open RoughRecursion

def read (x : ℕ) : ℕ :=
  if x < 36864 then FourthRouted.read x
  else if x ≤ 1216847 then FourthPrimeOracle.read x
  else primePrefix x

theorem read_correct (x : ℕ) : read x = primePrefix x := by
  unfold read
  split
  next small =>
    have eq := (congrFun FourthRouted.oracle_eq x).trans (FourthRough.oracle_correct x)
    simpa only [FourthRouted.oracle, if_pos small] using eq
  next _ =>
    split
    next small => exact FourthPrimeOracle.read_correct small
    next _ => rfl

theorem sifted_eq (v levels : ℕ) :
    eval read (descending levels) v = LegendreSieve.S v (8 + levels) :=
  eval_correct read levels ((8+levels)*(8+levels)) le_rfl (fun x _ => read_correct x) v

#print axioms read_correct
#print axioms sifted_eq

end OMA.S_mo_212985.FifthRough
