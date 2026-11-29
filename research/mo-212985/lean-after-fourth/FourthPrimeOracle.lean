import FourthTinyPrefix
import FourthSmallPrefix

namespace OMA.S_mo_212985.FourthPrimeOracle

open FourthMeissel
open scoped BigOperators

def read (x : ℕ) : ℕ := if x ≤ 1103 then FourthTinyPrefix.read x else FourthSmallPrefix.read x

theorem read_correct {x : ℕ} (hi : x ≤ 1216847) : read x = ∑ p ∈ x.primesLE, p := by
  unfold read
  split
  · rename_i lo
    exact FourthTinyPrefix.read_correct lo
  · exact FourthSmallPrefix.read_correct (by omega) hi

#print axioms read_correct

end OMA.S_mo_212985.FourthPrimeOracle
