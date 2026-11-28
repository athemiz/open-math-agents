import CertificadoDezesseis
import CemTrilhoesParte1
import CemTrilhoesParte2
import CemTrilhoesParte3
import CemTrilhoesParte4
import CemTrilhoesParte5
import CemTrilhoesParte6

namespace OMA.S_mo_212985.BitSieve.Certified.HundredTrillion
open OMA.S_mo_212985.Progress OMA.S_mo_212985.BitSieve

private theorem tests : allowedByResidues = allowed := funext allowedByResidues_eq

theorem checked_endpoint : Checked allowed 60030976 103572246995362 := by
  have h : Checked allowedByResidues 16777216 8729068693022 := by
    rw [tests]
    exact Sixteen.checked_endpoint
  have h := part1 h
  have h := part2 h
  have h := part3 h
  have h := part4 h
  have h := part5 h
  have h := part6 h
  simpa only [tests] using h

open Lean Elab Tactic
local elab "known_bracket" : tactic => do
  let env ← getEnv
  let name := `OMA.S_mo_212985.BitSieve.Certified.checked_343100
  let mods := [`CertificadoQuatro, `work.CertificadoQuatro, `outputs.CertificadoQuatro]
  let possible := mods.map (fun m => mkPrivateNameCore m name)
  let some anchor := possible.find? env.contains | throwError "missing bracket"
  let goal ← getMainGoal
  goal.assign (mkConst anchor)
  replaceMainGoal []

private theorem bracket : Checked allowed 343100 4811907078 := by known_bracket

theorem closed_range (x : ℤ) (mem : x ∈ integerSums ∩ nonprimeSums ∩ primeSums)
    (upper : x ≤ 103572246995362) : x = 28 :=
  uniqueness_of_prefixes 60030976 103572246995362 checked_endpoint.1 checked_endpoint.2 bracket.1 x mem upper

theorem original_search_range (x : ℤ) (mem : x ∈ integerSums ∩ nonprimeSums ∩ primeSums)
    (upper : x ≤ 100000000000000) : x = 28 := closed_range x mem (by omega)

#print axioms closed_range
#print axioms original_search_range

end OMA.S_mo_212985.BitSieve.Certified.HundredTrillion
