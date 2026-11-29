import LimiteInferiorQuartoEncontro

open OMA.S_mo_212985.Progress
open OMA.S_mo_212985.LowerFactors
open OMA.S_mo_212985.LowerFactors.Range.Fourth

example : State 100000000 304770374 2441520842299055 :=
  checked_before_fourth

example : State 304770375 304999999 2445116662950713 :=
  checked_after_fourth

example : State 304770375 305000000 2445116662950713 :=
  checked_through_305m

example : others (304770375 : ℤ) = total (296651209 : ℤ) :=
  fourth_lower_eq

example {b t : ℕ} (low : 100000000 ≤ b) (high : b ≤ 305000000) (np : ¬b.Prime) :
    others (b : ℤ) = total (t : ℤ) ↔ b = 304770375 ∧ t = 296651209 :=
  classify_fourth_lower_interval low high np

example {b t : ℕ} (low : 100000000 ≤ b) (high : b ≤ 305000000) :
    others (b : ℤ) = total (t : ℤ) ↔ b = 304770375 ∧ t = 296651209 :=
  classify_fourth_lower_all_cuts low high

#print axioms classify_fourth_lower_interval
#print axioms classify_fourth_lower_all_cuts
