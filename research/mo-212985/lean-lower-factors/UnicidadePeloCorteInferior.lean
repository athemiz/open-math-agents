import CrivoDosFatoresInferiores
import CertificadoAteDois26

namespace OMA.S_mo_212985.LowerFactors.Range

open Progress BitSieve BitSieve.Certified
open Lean Elab Term

/-- Read previously kernel-checked implications for the first 31 regions
of the published sixteen-million certificate. Its final region is unneeded. -/
local elab "earlierRegions" first:term : term => do
  let env ← getEnv
  let mut proof ← elabTerm first none
  for i in [33:64] do
    let decl := Name.str `OMA.S_mo_212985.BitSieve.Certified.Sixteen ("region_" ++ toString (i*262144))
    let mods := [`CertificadoDezesseis, `work.CertificadoDezesseis, `outputs.CertificadoDezesseis]
    let some name := (mods.map (fun m => mkPrivateNameCore m decl)).find? env.contains
      | throwError "missing certified sixteen-million region {decl}"
    proof := mkApp (mkConst name) proof
  return proof

theorem initial : State 16515072 16515072 8466553196402 := by
  have start : Checked allowedByResidues 8388608 2280311678414 := by
    simpa only [SixtySevenMillion.check_by_residues] using Eight.checked_endpoint
  have atBase : Checked allowedByResidues 16515072 8466553196402 := earlierRegions start
  exact ⟨atBase.1.symm,by omega⟩

theorem nonprimePrefixMonotone : Monotone others := by
  intro x y xy
  unfold others
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n hn
    obtain ⟨bounds,np⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp bounds).1,(Finset.mem_Icc.mp bounds).2.trans xy⟩,np⟩
  · intro n hn _
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    omega

private theorem strict_composite {a b : ℕ} (ab : a<b) (np : ¬b.Prime) :
    others (a : ℤ)<others (b : ℤ) := by
  unfold others
  have incl : ((Finset.Icc (1:ℤ) a).filter (fun n => ¬n.toNat.Prime)) ⊆
      ((Finset.Icc (1:ℤ) b).filter (fun n => ¬n.toNat.Prime)) := by
    intro x hx
    obtain ⟨bounds,h⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp bounds).1,by have := (Finset.mem_Icc.mp bounds).2; omega⟩,h⟩
  apply Finset.sum_lt_sum_of_subset incl (i := (b:ℤ))
  · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩,by simpa using np⟩
  · intro hb
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).2
    omega
  · omega
  · intro n hn _
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    omega

private theorem atStart : others (16515072 : ℤ)=127907256643726 := by
  have ps := initial.known
  have tri := twice_total 16515072
  have eq := partition (16515072 : ℤ)
  norm_num at ps tri
  linarith

theorem closed {last s : ℕ} (state : State 16515072 last s) (x : ℤ)
    (mem : x∈integerSums ∩ nonprimeSums ∩ primeSums) (upper : x≤others last) : x=28 := by
  by_cases small : x ≤ 128615914639624
  · have inside : x∈(integerSums ∩ nonprimeSums ∩ primeSums) ∩ Set.Iic (128615914639624:ℤ) := ⟨mem,small⟩
    rw [SixtySevenMillion.certified_interval] at inside
    exact Set.mem_singleton_iff.mp inside
  obtain ⟨⟨⟨t, tr⟩,b,np,nb⟩,_⟩ := mem
  change total t=x at tr
  change x=others b at nb
  have tpos : 0≤t := by
    by_contra! hn
    have ez : total t=0 := by simp [total,Finset.Icc_eq_empty_of_lt (show t<1 by omega)]
    omega
  have after : (16515072:ℤ)<b := by
    by_contra! before
    have := nonprimePrefixMonotone before
    rw [atStart] at this
    omega
  have bn : (b.toNat:ℤ)=b := Int.toNat_of_nonneg (by omega)
  have tn : (t.toNat:ℤ)=t := Int.toNat_of_nonneg tpos
  have inside : b.toNat≤last := by
    by_contra! beyond
    have strict := strict_composite beyond np
    rw [bn] at strict
    omega
  exact False.elim (state.clear b.toNat (by omega) inside np t.toNat (by rw [bn,tn,← nb,tr]))

#print axioms initial
#print axioms closed

end OMA.S_mo_212985.LowerFactors.Range
