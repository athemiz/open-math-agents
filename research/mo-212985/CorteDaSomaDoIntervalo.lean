import BaseDaProva

namespace OMA.S_mo_212985.IntervalCut

open Progress

/-- The difference between the nonprime and prime prefix sums at a lower cut. -/
noncomputable def intervalDifference (b : ℕ) : ℤ :=
  total (b : ℤ) - 2 * primes (b : ℤ)

theorem intervalDifference_eq (b : ℕ) :
    intervalDifference b = others (b : ℤ) - primes (b : ℤ) := by
  unfold intervalDifference
  linarith only [partition (b : ℤ)]

private theorem prime_step (n : ℕ) (hn : 1 ≤ n) :
    primes (↑(n + 1) : ℤ) = primes (n : ℤ) +
      (if (n + 1).Prime then (↑(n + 1) : ℤ) else 0) := by
  have segment : Finset.Icc (2 : ℤ) (↑(n + 1) : ℤ) =
      insert (↑(n + 1) : ℤ) (Finset.Icc 2 (n : ℤ)) := by
    ext z
    simp only [Finset.mem_Icc, Finset.mem_insert, Nat.cast_succ]
    omega
  have absent : (↑(n + 1) : ℤ) ∉ (Finset.Icc 2 (n : ℤ)).filter (fun z => z.toNat.Prime) := by
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.cast_succ]
    omega
  unfold primes
  rw [segment, Finset.filter_insert]
  by_cases hp : (n + 1).Prime
  · simp only [Int.toNat_natCast, hp, if_true, Finset.sum_insert absent, add_comm]
  · simp [hp]

private theorem total_step (n : ℕ) :
    total (↑(n + 1) : ℤ) = total (n : ℤ) + (↑(n + 1) : ℤ) := by
  have h := twice_total (n + 1)
  push_cast at h ⊢
  nlinarith only [h, twice_total n]

private theorem interval_step (n : ℕ) (hn : 1 ≤ n) :
    intervalDifference (n + 1) = intervalDifference n +
      (if (n + 1).Prime then -(↑(n + 1) : ℤ) else (↑(n + 1) : ℤ)) := by
  unfold intervalDifference
  rw [total_step, prime_step n hn]
  split <;> omega

/-- A nonprime successor contributes its full value to the difference. -/
theorem nonprime_successor_step {b : ℕ} (hb : 1 ≤ b) (nonprime : ¬ (b + 1).Prime) :
    intervalDifference (b + 1) = intervalDifference b + (↑(b + 1) : ℤ) := by
  simpa only [nonprime, if_false] using interval_step b hb

/-- A prime between two consecutive nonprime cuts gives a net step of one.
    The right cut is nonprime since the intermediate prime is odd. -/
theorem prime_intermediate_step {b : ℕ} (hb : 4 ≤ b) (middle : (b + 1).Prime) :
    ¬ (b + 2).Prime ∧ intervalDifference (b + 2) = intervalDifference b + 1 := by
  obtain ⟨k, odd⟩ := middle.odd_of_ne_two (by omega)
  have even : b + 2 = 2 * (k + 1) := by omega
  have last : ¬ (b + 2).Prime := by
    rw [even]
    exact Nat.not_prime_mul (by decide) (by omega)
  have first := interval_step b (by omega)
  simp only [middle, if_true] at first
  have second := nonprime_successor_step (b := b + 1) (by omega) last
  rw [show b + 1 + 1 = b + 2 by omega] at second
  exact ⟨last, by omega⟩

private theorem gap_of_add (d : ℕ) :
    ∀ a : ℕ, 4 ≤ a → ¬ (a + d).Prime →
      (d : ℤ) ≤ 2 * (intervalDifference (a + d) - intervalDifference a) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro a ha last
    by_cases zero : d = 0
    · subst d
      simp
    by_cases middle : (a + 1).Prime
    · have not_one : d ≠ 1 := by
        intro one
        apply last
        simpa only [one] using middle
      have step := (prime_intermediate_step ha middle).2
      have finish : a + 2 + (d - 2) = a + d := by omega
      have rest := ih (d - 2) (by omega) (a + 2) (by omega)
        (by rwa [finish])
      rw [finish] at rest
      omega
    · have step := nonprime_successor_step (by omega : 1 ≤ a) middle
      have finish : a + 1 + (d - 1) = a + d := by omega
      have rest := ih (d - 1) (by omega) (a + 1) (by omega)
        (by rwa [finish])
      rw [finish] at rest
      omega

/-- The increase to a nonprime cut is at least half the index difference. -/
theorem intervalDifference_gap {a b : ℕ} (ha : 4 ≤ a) (nonprime_b : ¬ b.Prime)
    (order : a ≤ b) :
    (b : ℤ) - a ≤ 2 * (intervalDifference b - intervalDifference a) := by
  have finish : a + (b - a) = b := by omega
  have gap := gap_of_add (b - a) a ha (by rwa [finish])
  simpa only [finish, Int.natCast_sub order] using gap

/-- The interval difference is strictly increasing on nonprime cuts at least four. -/
theorem intervalDifference_strictMonoOn :
    StrictMonoOn intervalDifference {b : ℕ | 4 ≤ b ∧ ¬ b.Prime} := by
  intro a ha b hb earlier
  have gap := intervalDifference_gap ha.1 hb.2 earlier.le
  omega

theorem intervalDifference_injective {a b : ℕ} (ha : 4 ≤ a) (hb : 4 ≤ b)
    (nonprime_a : ¬ a.Prime) (nonprime_b : ¬ b.Prime)
    (same : intervalDifference a = intervalDifference b) : a = b :=
  intervalDifference_strictMonoOn.injOn ⟨ha, nonprime_a⟩ ⟨hb, nonprime_b⟩ same

private theorem prime_sum_strict {a p : ℕ} (hp : p.Prime) (earlier : a < p) :
    primes (a : ℤ) < primes (p : ℤ) := by
  let A := (Finset.Icc (2 : ℤ) (a : ℤ)).filter (fun z => z.toNat.Prime)
  let B := (Finset.Icc (2 : ℤ) (p : ℤ)).filter (fun z => z.toNat.Prime)
  have sub : A ⊆ B := by
    intro z hz
    obtain ⟨range, hprime⟩ := Finset.mem_filter.mp hz
    obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp range
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨lo, by omega⟩, hprime⟩
  have mem : (p : ℤ) ∈ B := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨by exact_mod_cast hp.two_le, le_rfl⟩, by simpa using hp⟩
  have absent : (p : ℤ) ∉ A := by
    intro hz
    have hi := (Finset.mem_Icc.mp (Finset.mem_filter.mp hz).1).2
    omega
  change (∑ n ∈ A, n) < ∑ n ∈ B, n
  exact Finset.sum_lt_sum_of_subset sub mem absent (by exact_mod_cast hp.pos) (by
    intro z hz _
    have lo := (Finset.mem_Icc.mp (Finset.mem_filter.mp hz).1).1
    omega)

private theorem total_injective : Function.Injective (fun t : ℕ => total (t : ℤ)) := by
  apply StrictMono.injective
  apply strictMono_nat_of_lt_succ
  intro t
  have step := total_step t
  omega

/-- Two genuine hits with the same interval sum have the same three indices. -/
theorem same_interval_sum {B B' t t' p p' : ℕ}
    (large : 4 ≤ B) (large' : 4 ≤ B') (nonprime : ¬ B.Prime) (nonprime' : ¬ B'.Prime)
    (prime : p.Prime) (prime' : p'.Prime)
    (triangular : total (t : ℤ) = primes (p : ℤ))
    (triangular' : total (t' : ℤ) = primes (p' : ℤ))
    (lower : others (B : ℤ) = primes (p : ℤ))
    (lower' : others (B' : ℤ) = primes (p' : ℤ))
    (same : primes (p : ℤ) - primes (B : ℤ) = primes (p' : ℤ) - primes (B' : ℤ)) :
    B = B' ∧ t = t' ∧ p = p' := by
  have first : intervalDifference B = primes (p : ℤ) - primes (B : ℤ) := by
    rw [intervalDifference_eq, lower]
  have second : intervalDifference B' = primes (p' : ℤ) - primes (B' : ℤ) := by
    rw [intervalDifference_eq, lower']
  have eqB := intervalDifference_injective large large' nonprime nonprime'
    (first.trans (same.trans second.symm))
  have newLower : others (B : ℤ) = primes (p' : ℤ) := by simpa only [eqB] using lower'
  have eqV : primes (p : ℤ) = primes (p' : ℤ) := lower.symm.trans newLower
  have eqT : t = t' := total_injective (triangular.trans (eqV.trans triangular'.symm))
  have eqP : p = p' := by
    rcases lt_trichotomy p p' with before | equal | after
    · exact (ne_of_lt (prime_sum_strict prime' before) eqV).elim
    · exact equal
    · exact (ne_of_lt (prime_sum_strict prime after) eqV.symm).elim
  exact ⟨eqB, eqT, eqP⟩

#print axioms prime_intermediate_step
#print axioms intervalDifference_gap
#print axioms intervalDifference_strictMonoOn
#print axioms intervalDifference_injective
#print axioms same_interval_sum

end OMA.S_mo_212985.IntervalCut
