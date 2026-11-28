import ParidadeDaContagemPrima
import ReindexacaoDeDivisores

namespace OMA.S_mo_212985.TerminalParity

open scoped BigOperators

private def dyadicSum (f : ℕ → ℕ) (first : ℕ) : ℕ → ℕ
  | 0 => f first
  | bits + 1 => dyadicSum f first bits + dyadicSum f (first + 2 ^ bits) bits

private theorem dyadicSum_eq (f : ℕ → ℕ) (first bits : ℕ) :
    dyadicSum f first bits = ∑ i ∈ Finset.range (2 ^ bits), f (first + i) := by
  induction bits generalizing first with
  | zero => simp [dyadicSum]
  | succ bits ih =>
    simp only [dyadicSum, ih, pow_succ, Nat.mul_two]
    rw [Finset.sum_range_add]
    simp only [Nat.add_assoc]

private def boundedSum (f : ℕ → ℕ) (first count : ℕ) : ℕ → ℕ
  | 0 => if count = 0 then 0 else f first
  | bits + 1 =>
    if count ≤ 2 ^ bits then boundedSum f first count bits
    else dyadicSum f first bits + boundedSum f (first + 2 ^ bits) (count - 2 ^ bits) bits

private theorem boundedSum_eq (f : ℕ → ℕ) (first count bits : ℕ) (bound : count ≤ 2 ^ bits) :
    boundedSum f first count bits = ∑ i ∈ Finset.range count, f (first + i) := by
  induction bits generalizing first count with
  | zero =>
    simp only [pow_zero] at bound
    have hc : count = 0 ∨ count = 1 := by omega
    rcases hc with rfl | rfl <;> simp [boundedSum]
  | succ bits ih =>
    have hsize : count ≤ 2 ^ bits + 2 ^ bits := by simpa [pow_succ, Nat.mul_two] using bound
    by_cases hle : count ≤ 2 ^ bits
    · simpa only [boundedSum, if_pos hle] using ih first count hle
    · have hrem : count - 2 ^ bits ≤ 2 ^ bits := by omega
      rw [boundedSum, if_neg hle, dyadicSum_eq, ih _ _ hrem]
      have hsplit : count = 2 ^ bits + (count - 2 ^ bits) := by omega
      conv_rhs => rw [hsplit, Finset.sum_range_add]
      simp only [Nat.add_assoc]

private theorem fits_log2 (count : ℕ) : count ≤ 2 ^ (count.log2 + 1) := by
  by_cases hz : count = 0
  · simp [hz]
  · exact ((Nat.log2_lt hz).mp (Nat.lt_succ_self _)).le

private theorem sum_Icc_one_eq_sum_range {A : Type*} [AddCommMonoid A] (f : ℕ → A) (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, f k) = ∑ i ∈ Finset.range n, f (i + 1) := by
  refine Finset.sum_bij' (fun k _ => k - 1) (fun i _ => i + 1) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    have hk' := Finset.mem_Icc.mp hk
    exact Finset.mem_range.mpr (by omega)
  · intro i hi
    have hi' := Finset.mem_range.mp hi
    exact Finset.mem_Icc.mpr (by omega)
  · intro k hk
    have hk' := Finset.mem_Icc.mp hk
    omega
  · intro i _
    omega
  · intro k hk
    have hk' := Finset.mem_Icc.mp hk
    congr 1
    omega

private def pairRow (q count : ℕ) : ℕ :=
  boundedSum (fun i => q / (i + 1) - (i + 1)) 0 count (count.log2 + 1)

private theorem pairRow_eq (q count : ℕ) :
    pairRow q count = ∑ k ∈ Finset.Icc 1 count, (q / k - k) := by
  rw [pairRow, boundedSum_eq _ _ _ _ (fits_log2 count), sum_Icc_one_eq_sum_range]
  simp only [zero_add]

/-- The mathematical sum over a block of possible common divisors. -/
def squarefreePairBlock (n cap first width : ℕ) : ℕ :=
  ∑ i ∈ Finset.range width,
    if Squarefree (first + i) then
      ∑ k ∈ Finset.Icc 1 (cap / (first + i)), (n / ((first + i) * (first + i)) / k - k)
    else 0

/-- The same block evaluated with a packed mask and balanced summation. -/
def maskedPairBlock (n cap first width mask : ℕ) : ℕ :=
  boundedSum (fun i =>
    let d := first + i
    if !(mask.testBit i) then pairRow (n / (d * d)) (cap / d) else 0)
    0 width (width.log2 + 1)

theorem maskedPairBlock_eq (n cap first width mask : ℕ)
    (mask_correct : ∀ i < width, (!mask.testBit i) = decide (Squarefree (first + i))) :
    maskedPairBlock n cap first width mask = squarefreePairBlock n cap first width := by
  rw [maskedPairBlock, boundedSum_eq _ _ _ _ (fits_log2 width), squarefreePairBlock]
  apply Finset.sum_congr rfl
  intro i hi
  have hbit := mask_correct i (Finset.mem_range.mp hi)
  by_cases hs : Squarefree (first + i) <;> simp [hbit, hs, pairRow_eq]

theorem squarefreePairBlock_append {n cap first left right s₁ s₂ : ℕ}
    (left_eq : squarefreePairBlock n cap first left = s₁)
    (right_eq : squarefreePairBlock n cap (first + left) right = s₂) :
    squarefreePairBlock n cap first (left + right) = s₁ + s₂ := by
  rw [← left_eq, ← right_eq]
  unfold squarefreePairBlock
  rw [Finset.sum_range_add]
  simp only [Nat.add_assoc]

/-- The coprime pair count in characteristic two, as one squarefree sum. -/
theorem coprime_pair_count_eq_squarefreePairBlock (n : ℕ) :
    (∑ a ∈ Finset.Icc 1 n.sqrt, ∑ b ∈ Finset.Ioc a (n / a),
      if a.Coprime b then (1 : ZMod 2) else 0) = (squarefreePairBlock n n.sqrt 1 n.sqrt : ZMod 2) := by
  let indicator (d : ℕ) : ZMod 2 := if Squarefree d then 1 else 0
  calc
    _ = ∑ a ∈ Finset.Icc 1 n.sqrt, ∑ b ∈ Finset.Ioc a (n / a),
        ∑ d ∈ (a.gcd b).divisors, indicator d := by
      simp only [indicator, sum_squarefree_gcd_zmod_two]
    _ = ∑ d ∈ Finset.Icc 1 n.sqrt, ∑ k ∈ Finset.Icc 1 (n.sqrt / d),
        (n / (d * d) / k - k) • indicator d := sum_divisor_pairs n n.sqrt indicator
    _ = _ := by
      rw [sum_Icc_one_eq_sum_range, squarefreePairBlock, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Nat.add_comm i 1]
      by_cases h : Squarefree (1 + i)
      · simp [indicator, h, Nat.cast_sum]
      · simp [indicator, h]

end OMA.S_mo_212985.TerminalParity

#print axioms OMA.S_mo_212985.TerminalParity.coprime_pair_count_eq_squarefreePairBlock
