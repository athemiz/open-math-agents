import BaseDaProva

namespace OMA.S_mo_212985.NonprimeWindow

open Progress

private theorem cutoff_step (n : ℕ) :
    others ((n + 1 : ℕ) : ℤ) = others (n : ℤ) +
      if (n + 1).Prime then 0 else (n : ℤ) + 1 := by
  have interval : Finset.Icc (1 : ℤ) ((n : ℤ) + 1) =
      insert ((n : ℤ) + 1) (Finset.Icc 1 (n : ℤ)) := by
    ext z
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  unfold others
  rw [Nat.cast_add, Nat.cast_one, interval, Finset.filter_insert]
  by_cases prime : (n + 1).Prime
  · simp [prime]
  · have fresh : (n : ℤ) + 1 ∉ (Finset.Icc 1 (n : ℤ)).filter (fun z => ¬ z.toNat.Prime) := by simp
    simp [prime, fresh, add_comm]

/-- Twice the moments of the nonprime positions, measured from either end.
The count k is shared by all four inequalities. -/
private theorem moments (a d : ℕ) (large : 4 ≤ a) :
    ∃ k : ℕ, k ≤ d ∧ d ≤ 2*k + (if (a+d).Prime then 1 else 0) ∧
      let K := (k : ℤ)
      let A := (a : ℤ)
      let B := ((a+d : ℕ) : ℤ)
      let D := 2 * (others B - others A)
      2*K*A + K*(K+1) ≤ D ∧ D ≤ 2*K*A + 2*K*(K+1) ∧
      K*(K-1) ≤ 2*K*B-D ∧
      2*K*B-D ≤ 2*K*(K-1) + (if (a+d).Prime then 2*K else 0) := by
  induction d with
  | zero => exact ⟨0, by simp⟩
  | succ d ih =>
    obtain ⟨k, rank, width, fl, fu, bl, bu⟩ := ih
    have update := cutoff_step (a+d)
    by_cases next : (a+d+1).Prime
    · have prev : ¬(a+d).Prime := by
        intro old
        have odd₁ := old.eq_two_or_odd.resolve_left (by omega)
        have odd₂ := next.eq_two_or_odd.resolve_left (by omega)
        omega
      simp only [prev, if_false, Nat.add_zero] at width bu
      refine ⟨k, by omega, ?_, ?_⟩
      · simpa only [Nat.add_succ, next, if_true] using (show d+1 ≤ 2*k+1 by omega)
      dsimp only
      simp only [Nat.add_succ, next, if_true, add_zero] at update ⊢
      rw [update]
      push_cast at fl fu bl bu ⊢
      exact ⟨fl, fu, by linarith, by linarith⟩
    · have w : d ≤ 2*k+1 := by split_ifs at width <;> omega
      refine ⟨k+1, by omega, ?_, ?_⟩
      · simpa only [Nat.add_succ, next, if_false, Nat.add_zero] using
          (show d+1 ≤ 2*(k+1) by omega)
      have bu' : 2*(k:ℤ)*((a+d : ℕ):ℤ)-2*(others (a+d : ℕ) - others a) ≤
          2*(k:ℤ)*(k-1)+2*k := by split_ifs at bu <;> linarith
      dsimp only
      simp only [Nat.add_succ, next, if_false, add_zero] at update ⊢
      rw [update]
      push_cast at fl fu bl bu' ⊢
      have l : (k:ℤ) ≤ d := by exact_mod_cast rank
      have u : (d:ℤ) ≤ 2*k+1 := by exact_mod_cast w
      exact ⟨by nlinarith only [fl,l], by nlinarith only [fu,u],
        by nlinarith only [bl], by nlinarith only [bu']⟩

theorem end_bounds {a b : ℕ} (large : 4 ≤ a) (order : a ≤ b) (last : ¬ b.Prime) :
    ∃ k : ℕ, let K := (k : ℤ)
             let D := 2 * (others (b : ℤ) - others (a : ℤ))
             (2*K*a + K*(K+1) ≤ D ∧ D ≤ 2*K*a + 2*K*(K+1)) ∧
             (2*K*b - 2*K*(K-1) ≤ D ∧ D ≤ 2*K*b - K*(K-1)) ∧
             k ≤ b-a ∧ b-a ≤ 2*k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le order
  obtain ⟨k, lo, hi, fl, fu, bl, bu⟩ := moments a d large
  dsimp only at *
  simp only [last, if_false, add_zero] at hi bu
  refine ⟨k, ⟨fl, fu⟩, ⟨by linarith, by linarith⟩, by omega, by omega⟩

#print axioms end_bounds

end OMA.S_mo_212985.NonprimeWindow
