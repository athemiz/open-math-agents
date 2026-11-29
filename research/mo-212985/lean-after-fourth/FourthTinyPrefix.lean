import FourthMeissel
import SomaDaMascaraPrima
import FourthCubeRows

namespace OMA.S_mo_212985.FourthTinyPrefix

open FourthMeissel BitSieve BitSieve.Certified.FourthCubeRows Progress

set_option exponentiation.threshold 2048

private def bits : List ℕ → ℕ
  | [] => 0
  | p :: tail => (2 ^ p) ||| bits tail

private theorem test_bits (ps : List ℕ) (i : ℕ) : (bits ps).testBit i = true ↔ i ∈ ps := by
  induction ps with
  | nil => simp [bits]
  | cons p tail ih =>
    rw [bits, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, ih, List.mem_cons]
    exact or_congr eq_comm Iff.rfl

def smallMask : ℕ := bits ((rows 1).map Prod.fst)

private theorem indices : (rows 1).map Prod.fst = primesThrough 1103 := by
  rw [rows_ok]
  simp [rowTable, List.map_map, Function.comp_def]

theorem smallMask_ok {i : ℕ} (hi : i ≤ 1103) : smallMask.testBit i = true ↔ i.Prime := by
  rw [smallMask, test_bits, indices, mem_primesThrough]
  simp [hi]

def composite : ℕ := ((1 <<< 1103) - 1) ^^^ (smallMask >>> 1)

def read (x : ℕ) : ℕ := primeMaskWeight 0 x 11 composite

theorem read_correct {x : ℕ} (hi : x ≤ 1103) : read x = primePrefix x := by
  have correct (i : ℕ) (ix : i < x) : composite.testBit i = false ↔ (0 + 1 + i).Prime := by
    have bit : (((1 : ℕ) <<< 1103) - 1).testBit i = true := by
      have bound : i < 1103 := by omega
      simpa only [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one,
        decide_eq_true_eq] using bound
    rw [composite, Nat.testBit_xor, bit, Nat.testBit_shiftRight, Nat.zero_add]
    simpa using (smallMask_ok (i := 1 + i) (by omega))
  have step := aggregate_mask (base := 0) (width := x) (depth := 11) (composite := composite)
    (delta := read x) (by omega) correct rfl
  have zero : primes (0 : ℤ) = 0 := by decide
  simp only [Nat.cast_zero, zero, zero_add] at step
  exact_mod_cast step.symm.trans (cast_primePrefix x).symm

#print axioms smallMask_ok
#print axioms read_correct

end OMA.S_mo_212985.FourthTinyPrefix
