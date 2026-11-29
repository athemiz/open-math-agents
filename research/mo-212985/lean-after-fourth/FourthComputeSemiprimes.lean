import FourthSmallPrefix
import FourthSemiprimeEval

namespace OMA.S_mo_212985.FourthMeissel

open BitSieve BitSieve.Certified.FourthCubeRows

private theorem p_bit {p : ℕ} (lo : 1103 < p) (hi : p ≤ 36651) :
    FourthSmallBand001.mask.testBit (p - 1104) = false ↔ p.Prime := by
  have idx : p - 1104 < 262144 := by omega
  have bit := mask_segment_prime_iff (a := 1103) (offset := 0) (k := 262144)
    (rows_ok 262144) (by decide) (by decide) (by decide) FourthSmallBand001.mask_ok (by decide) idx
  rw [testBit_lowBits_shiftRight idx, Nat.zero_add, show 1103 + 0 + 1 + (p - 1104) = p by omega] at bit
  exact bit

def computed (first stop : ℕ) : ℕ :=
  evalSlice 1343338849 1103 FourthSmallBand001.mask FourthSmallPrefix.read first stop

theorem computed_join {a b c left right sum : ℕ} (ab : a ≤ b) (bc : b ≤ c)
    (l : computed a b = left) (r : computed b c = right) (numeric : left + right = sum) :
    computed a c = sum :=
  (slice_join ab bc).trans ((congrArg₂ (· + ·) l r).trans numeric)

theorem computed_sound : computed 1104 36652 = semiprimeSum 1343338849 1103 := by
  have rootNat : (1343338849 : ℕ).sqrt = 36651 := (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  apply evalSemiprimes_sound (show 36652 = (1343338849 : ℕ).sqrt + 1 by rw [rootNat])
  · intro p hp hroot
    exact p_bit hp (by omega)
  · intro p hp hroot
    exact FourthSmallPrefix.read_correct (by omega) (by omega)
  · intro p hp hroot
    have p0 : 0 < p := by omega
    have lb : p ≤ 1343338849 / p := (Nat.le_div_iff_mul_le p0).mpr (Nat.le_sqrt.mp hroot)
    have up : 1343338849 / p ≤ 1216847 := calc
      _ ≤ 1343338849 / 1104 := Nat.div_le_div_left hp (by decide)
      _ ≤ _ := by decide
    exact FourthSmallPrefix.read_correct (by omega) up

#print axioms computed_sound

end OMA.S_mo_212985.FourthMeissel
