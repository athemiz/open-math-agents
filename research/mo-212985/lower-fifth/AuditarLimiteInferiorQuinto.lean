import LimiteInferiorQuintoEncontro

open OMA.S_mo_212985.Progress
open OMA.S_mo_212985.LowerFactors
open OMA.S_mo_212985.LowerFactors.Range.Fifth

example : State 305000000 419791180 4555414934306181 :=
  checked_before_fifth

example {b t : ℕ} (lo : 305000000 ≤ b) (hi : b ≤ 419791180) (np : ¬b.Prime) :
    others (b : ℤ) ≠ total (t : ℤ) :=
  clear_before_fifth lo hi np

example : others (419791181 : ℤ) = total (408795555 : ℤ) :=
  fifth_lower_eq

#print axioms clear_before_fifth
#print axioms fifth_lower_eq
