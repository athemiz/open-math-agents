import FaseDosDoisRadicais

namespace OMA.S_mo_212985.BilateralPrimeGrid

open Progress TwoSquareTest RadicalPhase

/-- Difference between the labels of the two grid points strictly straddling a phase. -/
noncomputable def labelDistance (q : ℕ) (phase : ℝ) : ℤ :=
  (⌊(q : ℝ)*phase⌋+1) - (⌈(q : ℝ)*phase⌉-1)

private theorem label_distance_values (q : ℕ) (x : ℝ) :
    (labelDistance q x = 2 ↔ ∃ m : ℤ, (m : ℝ) = (q : ℝ)*x) ∧
    (labelDistance q x = 1 ∨ labelDistance q x = 2) := by
  let v := (q : ℝ) * x
  have lower := Int.floor_le v
  have upper := Int.le_ceil v
  have a : ⌊v⌋ ≤ ⌈v⌉ := by exact_mod_cast lower.trans upper
  have b := Int.ceil_le_floor_add_one v
  change (⌊v⌋+1-(⌈v⌉-1) = 2 ↔ ∃ m : ℤ, (m : ℝ) = v) ∧
    (⌊v⌋+1-(⌈v⌉-1) = 1 ∨ ⌊v⌋+1-(⌈v⌉-1) = 2)
  refine ⟨⟨?_, ?_⟩, by omega⟩
  · intro two
    have same : ⌊v⌋ = ⌈v⌉ := by omega
    exact ⟨⌊v⌋, le_antisymm lower (same ▸ upper)⟩
  · rintro ⟨m, eq⟩
    rw [← eq]
    simp

theorem label_distance_one_or_two (q : ℕ) (x : ℝ) :
    labelDistance q x = 1 ∨ labelDistance q x = 2 :=
  (label_distance_values q x).2

private lemma nonnegative_prime_sum (b : ℕ) : 0 ≤ primes (b : ℤ) := by
  unfold primes
  apply Finset.sum_nonneg
  intro i hi
  have lo := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).1
  omega

private lemma rat_iff_int {y u : ℤ} (hy : 0 ≤ y) (hu : 0 ≤ u) :
    (∃ r : ℚ, (r : ℝ) = gap y u) ↔ ∃ m : ℤ, (m : ℝ) = gap y u := by
  rcases hu.eq_or_lt with eq | pos
  · subst u
    simp [gap]
  · exact rational_gap_iff_integral hy pos

theorem distance_two_iff_rational {y u : ℤ} (hy : 0 ≤ y) (hu : 0 ≤ u)
    {q : ℕ} (qpos : 0 < q) (k : ℤ) :
    labelDistance q ((k : ℝ)-gap y u) = 2 ↔
      ∃ r : ℚ, (r : ℝ) = gap y u := by
  rw [(label_distance_values q _).1]
  constructor
  · rintro ⟨m, eq⟩
    refine ⟨(k : ℚ) - (m : ℚ)/q, ?_⟩
    push_cast
    have pos : 0 < (q : ℝ) := by exact_mod_cast qpos
    have quot : (m : ℝ)/q = (k : ℝ)-gap y u := (div_eq_iff pos.ne').mpr (by linarith)
    linarith
  · intro rational
    obtain ⟨n, root⟩ := (rat_iff_int hy hu).mp rational
    refine ⟨(q : ℤ)*(k-n), ?_⟩
    push_cast
    rw [root]

theorem original_iff_adjacent_labels {q : ℕ} (qpos : 0 < q) (shift : ℕ → ℤ) :
    integerSums ∩ nonprimeSums ∩ primeSums = {28} ↔
      ∀ p : ℕ, p.Prime → primes p ≠ 28 →
        labelDistance q ((shift p : ℝ) - gap (primes p) (primes (endpoint (primes p)))) = 1 := by
  rw [conjecture_iff_irrational]
  constructor
  · intro hyp p prime different
    rcases (label_distance_values q ((shift p : ℝ) -
        gap (primes p) (primes (endpoint (primes p))))).2 with one | two
    · exact one
    · exact False.elim (hyp p prime different ((distance_two_iff_rational (nonnegative_prime_sum p)
        (nonnegative_prime_sum _) qpos (shift p)).mp two))
  · intro hyp p prime different rational
    have two := (distance_two_iff_rational (nonnegative_prime_sum p)
      (nonnegative_prime_sum _) qpos (shift p)).mpr rational
    have one := hyp p prime different
    omega

#print axioms distance_two_iff_rational
#print axioms original_iff_adjacent_labels

end OMA.S_mo_212985.BilateralPrimeGrid
