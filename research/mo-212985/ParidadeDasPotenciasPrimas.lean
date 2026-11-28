import ParidadeDaContagemPrima
import CertificadoQuatro
import CotaPonderadaDosPrimos

namespace OMA.S_mo_212985.TerminalParity

open Progress BitSieve
open Lean Elab Term Tactic

set_option maxRecDepth 100000
set_option maxHeartbeats 0

local elab "four_decl " suffix:ident : term => do
  let env ← getEnv
  let name := `OMA.S_mo_212985.BitSieve.Certified ++ suffix.getId
  let names := [`CertificadoQuatro, `work.CertificadoQuatro, `outputs.CertificadoQuatro].map
    (fun modName => mkPrivateNameCore modName name)
  let some result := names.find? env.contains | throwError "missing CertificadoQuatro declaration {name}"
  return mkConst result

local elab "kernel_rfl" : tactic => do
  let goal ← getMainGoal
  match ← goal.getType with
  | .app (.app (.app (.const ``Eq us) α) _) rhs =>
    goal.assign (mkApp2 (mkConst ``Eq.refl us) α rhs)
    replaceMainGoal []
  | _ => throwError "expected an equality"

private def bits5989 : ℕ := 0x1beffffffefffbffbbffffbefffebfebeefafbbffbefefbeffbfbbffffffefaeffffefbfefeefbffeffaebbebfffbfffffffbfefeefbeffffffbbebffbaffffbafbffffefaefbffaefbfbefbefffffffbbffeffbffefbefffebeffefffffeebbfffeffefeffbfbbffefbffffffbefbebffbeeffffbfbffbfffaffafbbefbffeebfefbfbeebffbfefbffeffefbfefffffffbffeeffebeebbfffffbfbfffeefaffffbffbffbeffbefafbafffeffffbefbfbfffbeffebfffffbaefbffeffaffffbefbbeffffaffeffefbfffeffbefeffaffbffffffefefbfebfebeffaffaffafbfefffffeffffaefffbeebfffbffb

private theorem checked5989 : Checked allowed 5989 2174734 :=
  extend_binary_segment (a := 4096) (offset := 0) (k := 1893) (subMask := bits5989)
    (four_decl rows_4096_262144_ok) (by decide) (by decide) (by decide) (four_decl whole_4096_bits)
    (by decide) (four_decl checked_4096) (by kernel_rfl) (by kernel_rfl)

private def bits6174 : ℕ := 0x2ffbffbf

private theorem checked6174 : Checked allowed 6174 2302589 :=
  extend_binary_segment (a := 4096) (offset := 2048) (k := 30) (subMask := bits6174)
    (four_decl rows_4096_262144_ok) (by decide) (by decide) (by decide) (four_decl whole_4096_bits)
    (by decide) (four_decl checked_6144) (by kernel_rfl) (by kernel_rfl)

private def bits485137 : ℕ := 0xfbfbfeffeffffeffffbbeffeffefefffffbffbffffffffbfffffbffffffffffffffbffefffffeffffffffffbfefefbffbfffefbfffffbffbfffffffffffbbfffefeebfeffffeffffffffbffbffffffffeebffffffaffbfbffffef

private theorem checked485137 : Checked allowed 485137 9350668897 :=
  extend_binary_segment (a := 266240) (offset := 218172) (k := 725) (subMask := bits485137)
    (four_decl rows_4096_262144_ok) (by decide) (by decide) (by decide) (four_decl whole_266240_bits)
    (by decide) (four_decl checked_484412) (by kernel_rfl) (by kernel_rfl)

/-- At a cutoff containing 2, the prime count and the prime sum have opposite parity. -/
theorem prime_card_zmod_two_of_sum {r s : ℕ} (lo : 2 ≤ r) (eq : primes (r : ℤ) = s) :
    ((Nat.primesLE r).card : ZMod 2) = (s : ZMod 2) + 1 := by
  let all := Nat.primesLE r
  have htwo : 2 ∈ all := Nat.mem_primesLE.mpr ⟨lo, Nat.prime_two⟩
  have hs : (∑ p ∈ all, (p : ZMod 2)) = (s : ZMod 2) := by
    have castEq := congrArg (fun z : ℤ => (z : ZMod 2))
      ((TerminalPrimePower.primes_eq_sum_primesLE r).symm.trans eq)
    push_cast at castEq
    simpa only [all, Int.cast_natCast] using castEq
  have oddSum : (∑ p ∈ all.erase 2, (p : ZMod 2)) = ((all.erase 2).card : ZMod 2) := by
    calc
      (∑ p ∈ all.erase 2, (p : ZMod 2)) = ∑ _ ∈ all.erase 2, (1 : ZMod 2) := by
        apply Finset.sum_congr rfl
        intro p hp
        obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hp
        exact ZMod.natCast_eq_one_iff_odd.mpr ((Nat.prime_of_mem_primesLE mem).odd_of_ne_two ne)
      _ = _ := by simp
  have eraseSum : (∑ p ∈ all.erase 2, (p : ZMod 2)) = ∑ p ∈ all, (p : ZMod 2) := by
    simpa only [show ((2 : ℕ) : ZMod 2) = 0 by decide, add_zero] using
      Finset.sum_erase_add all (fun p : ℕ => (p : ZMod 2)) htwo
  have eraseCard : ((all.erase 2).card : ZMod 2) + 1 = (all.card : ZMod 2) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      congrArg (fun n : ℕ => (n : ZMod 2)) (Finset.card_erase_add_one htwo)
  change (all.card : ZMod 2) = (s : ZMod 2) + 1
  rw [← eraseCard, ← oddSum, eraseSum, hs]

private def fastParity (r : ℕ) : ZMod 2 :=
  if r = 5989 then 1 else if r = 6174 then 0 else if r = 485137 then 0 else (Nat.primesLE r).card

private theorem fastParity_ok (r : ℕ) : fastParity r = ((Nat.primesLE r).card : ZMod 2) := by
  unfold fastParity
  split
  · next h =>
    subst r
    exact ((prime_card_zmod_two_of_sum (by decide) checked5989.1.symm).trans (by decide)).symm
  split
  · next h =>
    subst r
    exact ((prime_card_zmod_two_of_sum (by decide) checked6174.1.symm).trans (by decide)).symm
  split
  · next h =>
    subst r
    exact ((prime_card_zmod_two_of_sum (by decide) checked485137.1.symm).trans (by decide)).symm
  · rfl

private def firstRoots : List ℕ :=
  [5989, 329, 77, 32, 18, 12, 8, 6, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private def secondRoots : List ℕ :=
  [485137, 6174, 696, 188, 78, 42, 26, 18, 13, 10, 8, 7, 6, 5, 5, 4, 4, 3, 3, 3, 3, 3,
    2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem firstRoots_ok (e : ℕ) (lo : 2 ≤ e) (hi : e ≤ 25) :
    Nat.nthRoot e 35872267 = (firstRoots[e - 2]?).getD 0 := by
  apply Nat.nthRoot_eq_of_le_of_lt <;> interval_cases e <;> decide +kernel

private theorem secondRoots_ok (e : ℕ) (lo : 2 ≤ e) (hi : e ≤ 37) :
    Nat.nthRoot e 235357947067 = (secondRoots[e - 2]?).getD 0 := by
  apply Nat.nthRoot_eq_of_le_of_lt <;> interval_cases e <;> decide +kernel

/-- The higher prime powers up to the first endpoint have odd cardinality. -/
theorem higherPrimePowerCount_parity_35872267 :
    (higherPrimePowerCount 35872267 : ZMod 2) = 1 := by
  rw [higherPrimePowerCount, show (35872267 : ℕ).log2 = 25 by decide +kernel, Nat.cast_sum]
  calc
    _ = ∑ e ∈ Finset.Icc 2 25, fastParity ((firstRoots[e - 2]?).getD 0) := by
      apply Finset.sum_congr rfl
      intro e he
      obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp he
      rw [← fastParity_ok, firstRoots_ok e lo hi]
    _ = 1 := by decide +kernel

/-- The higher prime powers up to the second endpoint have even cardinality. -/
theorem higherPrimePowerCount_parity_235357947067 :
    (higherPrimePowerCount 235357947067 : ZMod 2) = 0 := by
  rw [higherPrimePowerCount, show (235357947067 : ℕ).log2 = 37 by decide +kernel, Nat.cast_sum]
  calc
    _ = ∑ e ∈ Finset.Icc 2 37, fastParity ((secondRoots[e - 2]?).getD 0) := by
      apply Finset.sum_congr rfl
      intro e he
      obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp he
      rw [← fastParity_ok, secondRoots_ok e lo hi]
    _ = 0 := by decide +kernel

end OMA.S_mo_212985.TerminalParity

#print axioms OMA.S_mo_212985.TerminalParity.higherPrimePowerCount_parity_35872267
#print axioms OMA.S_mo_212985.TerminalParity.higherPrimePowerCount_parity_235357947067
