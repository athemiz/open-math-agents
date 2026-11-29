import upper248_RankWindow

namespace OMA.S_mo_212985.PrimeWindow

open Progress

private def ceilDiv (d a : ℕ) : ℕ := (d + (a - 1)) / a

/-- Test whether some nonnegative rank fits the prime-sum difference in the window. -/
def upperPossible (n R : ℕ) (delta : ℤ) : Bool :=
  if 0 ≤ delta then
    decide (ceilDiv delta.toNat (n + R) ≤ delta.toNat / n)
  else
    decide (ceilDiv (-delta).toNat n ≤ (-delta).toNat / (n - R))

/-- The rank of a genuine prime interval bounds its sum using the two cutoffs. -/
theorem prime_difference_bounds {a b : ℕ} (order : a ≤ b) :
    ∃ k : ℕ, (a : ℤ) * k ≤ primes (b : ℤ) - primes (a : ℤ) ∧
      primes (b : ℤ) - primes (a : ℤ) ≤ (b : ℤ) * k := by
  obtain ⟨e, nonnegative, maximum, sumEq⟩ :=
    UpperRankWindow.tail_envelope (W := b - a) order (by omega)
  rw [Int.ofNat_sub order, sub_mul] at maximum
  exact ⟨(UpperRankWindow.tail a b).card,
    by linarith only [sumEq, nonnegative], by linarith only [sumEq, maximum]⟩

private theorem ceil_le_floor {d a b k : ℕ} (apos : 0 < a) (bpos : 0 < b)
    (lower : a * k ≤ d) (upper : d ≤ b * k) : ceilDiv d b ≤ d / a := by
  have floor : k ≤ d / a := (Nat.le_div_iff_mul_le apos).2 (by rwa [mul_comm])
  have ceiling : ceilDiv d b ≤ k := by
    unfold ceilDiv
    apply (Nat.div_le_iff_le_mul bpos).2
    rw [mul_comm k b]
    omega
  exact ceiling.trans floor

private theorem ceil_le_floor_of_int {d : ℤ} {a b k : ℕ} (apos : 0 < a) (bpos : 0 < b)
    (lower : (a : ℤ) * k ≤ d) (upper : d ≤ (b : ℤ) * k) :
    ceilDiv d.toNat b ≤ d.toNat / a := by
  have nonnegative : 0 ≤ d := (by positivity : 0 ≤ (a : ℤ) * k).trans lower
  rw [← Int.toNat_of_nonneg nonnegative] at lower upper
  exact ceil_le_floor (k := k) apos bpos (by exact_mod_cast lower) (by exact_mod_cast upper)

/-- A prime-prefix value at any cutoff in the window passes the corresponding rank test. -/
theorem upperPossible_of_value {n R q : ℕ} {delta : ℤ}
    (positive : 0 < n) (radius : R < n) (lower : n - R ≤ q) (upper : q ≤ n + R)
    (value : delta = primes (q : ℤ) - primes (n : ℤ)) :
    upperPossible n R delta = true := by
  by_cases forward : n ≤ q
  · obtain ⟨k, lo, hi⟩ := prime_difference_bounds forward
    rw [← value] at lo hi
    have nonnegative : 0 ≤ delta := (by positivity : 0 ≤ (n : ℤ) * k).trans lo
    have wide : (q : ℤ) * k ≤ ((n + R : ℕ) : ℤ) * k :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast upper) (by positivity)
    simp only [upperPossible, if_pos nonnegative, decide_eq_true_eq]
    exact ceil_le_floor_of_int positive (by omega) lo (hi.trans wide)
  · obtain ⟨k, lo, hi⟩ := prime_difference_bounds (by omega : q ≤ n)
    have negValue : primes (n : ℤ) - primes (q : ℤ) = -delta := by omega
    rw [negValue] at lo hi
    by_cases nonnegative : 0 ≤ delta
    · have aux : 0 ≤ -delta := (by positivity : 0 ≤ (q : ℤ) * k).trans lo
      have zero : delta = 0 := by omega
      rw [zero]
      have acceptsZero := ceil_le_floor (d := 0) (k := 0) positive
        (show 0 < n + R by omega) (by simp) (by simp)
      simpa [upperPossible] using acceptsZero
    · have wide : ((n - R : ℕ) : ℤ) * k ≤ (q : ℤ) * k :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast lower) (by positivity)
      simp only [upperPossible, if_neg nonnegative, decide_eq_true_eq]
      exact ceil_le_floor_of_int (by omega) positive (wide.trans lo) hi

#print axioms prime_difference_bounds
#print axioms upperPossible_of_value

end OMA.S_mo_212985.PrimeWindow
