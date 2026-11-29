import SmoothBrackets

namespace OMA.S_mo_212985.ActualSmoothEndpoints

open Progress SmoothBrackets

private theorem total_eq_tr (n : ℕ) : total (n : ℤ) = (tr n : ℤ) := by
  have twice := twice_total n
  unfold tr
  push_cast
  omega

private theorem filtered_total_mono (keep : ℤ → Prop) [DecidablePred keep] :
    Monotone (fun b : ℤ => ∑ k ∈ (Finset.Icc 1 b).filter keep, k) := by
  intro a b hab
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro k hk
    obtain ⟨kin, hkeep⟩ := Finset.mem_filter.mp hk
    obtain ⟨hlow, hhigh⟩ := Finset.mem_Icc.mp kin
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlow, hhigh.trans hab⟩, hkeep⟩
  · intro k hk _
    have hlow := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
    omega

private theorem total_mono : Monotone total := by
  change Monotone (fun b : ℤ => ∑ k ∈ Finset.Icc 1 b, k)
  simpa using filtered_total_mono (fun _ => True)

private theorem others_mono : Monotone others :=
  filtered_total_mono (fun k => ¬ k.toNat.Prime)

private theorem others_step {b : ℕ} (positive : 0 < b) (nonprime : ¬ b.Prime) :
    others (b : ℤ) = others ((b : ℤ) - 1) + (b : ℤ) := by
  have interval : Finset.Icc 1 (b : ℤ) =
      insert (b : ℤ) (Finset.Icc 1 ((b : ℤ) - 1)) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have fresh : (b : ℤ) ∉ (Finset.Icc 1 ((b : ℤ) - 1)).filter
      (fun k => ¬ k.toNat.Prime) := by
    simp
  unfold others
  rw [interval, Finset.filter_insert]
  simp [nonprime, fresh, add_comm]

private theorem nonprime_endpoint {r : Row} (hr : r ∈ smoothCutoffs ∨ r ∈ smoothTargets) :
    ¬ r.b.Prime := by
  obtain ⟨aboveOne, belowEndpoint, divides, _, _⟩ := row_facts hr
  intro prime
  rcases (Nat.dvd_prime prime).mp divides with one | endpoint <;> omega

private theorem others_eq_lower {r : Row} (hr : r ∈ smoothCutoffs ∨ r ∈ smoothTargets)
    (genuine : primes (r.b : ℤ) = (r.primeMass : ℤ)) :
    others (r.b : ℤ) = (lower r : ℤ) := by
  obtain ⟨_, _, _, mass_le_total, _⟩ := row_facts hr
  have split := partition (r.b : ℤ)
  rw [genuine, total_eq_tr] at split
  rw [lower, Nat.cast_sub mass_le_total]
  omega

/-- An actual nonprime prefix at a certified cutoff lies strictly between
two consecutive triangular sums. -/
theorem smooth_cutoff_not_triangular {r : Row} (hr : r ∈ smoothCutoffs)
    (genuine : primes (r.b : ℤ) = (r.primeMass : ℤ)) :
    others (r.b : ℤ) ∉ integerSums := by
  obtain ⟨left, right⟩ := cutoff_brackets hr
  have lower_eq := others_eq_lower (Or.inl hr) genuine
  have below : total (r.t : ℤ) < others (r.b : ℤ) := by
    rw [total_eq_tr, lower_eq]
    exact_mod_cast left
  have above : others (r.b : ℤ) < total (↑(r.t + 1) : ℤ) := by
    rw [total_eq_tr, lower_eq]
    exact_mod_cast right
  rintro ⟨n, equal⟩
  change total n = others (r.b : ℤ) at equal
  by_cases position : n ≤ (r.t : ℤ)
  · have bound := total_mono position
    rw [equal] at bound
    exact (not_le_of_gt below) bound
  · have next : (↑(r.t + 1) : ℤ) ≤ n := by omega
    have bound := total_mono next
    rw [equal] at bound
    exact (not_le_of_gt above) bound

/-- An actual lower crossing jumps over the certified triangular target.
Monotonicity excludes every integer endpoint of the nonprime sequence. -/
theorem smooth_target_not_nonprime {r : Row} (hr : r ∈ smoothTargets)
    (genuine : primes (r.b : ℤ) = (r.primeMass : ℤ)) :
    total (r.t : ℤ) ∉ nonprimeSums := by
  obtain ⟨_, factor_lt, _, _, enough_mass⟩ := row_facts (Or.inr hr)
  have cut_eq := others_eq_lower (Or.inr hr) genuine
  have step := others_step (by omega : 0 < r.b) (nonprime_endpoint (Or.inr hr))
  rw [cut_eq] at step
  obtain ⟨left, right⟩ := target_brackets hr
  have before : others ((r.b : ℤ) - 1) < total (r.t : ℤ) := by
    have bracket : (↑(lower r - r.b) : ℤ) < (tr r.t : ℤ) := by exact_mod_cast left
    rw [Nat.cast_sub enough_mass] at bracket
    rw [total_eq_tr]
    omega
  have after : total (r.t : ℤ) < others (r.b : ℤ) := by
    rw [total_eq_tr, cut_eq]
    exact_mod_cast right
  rintro ⟨n, _, equal⟩
  change total (r.t : ℤ) = others n at equal
  by_cases position : n < (r.b : ℤ)
  · have bound := others_mono (show n ≤ (r.b : ℤ) - 1 by omega)
    rw [← equal] at bound
    exact (not_le_of_gt before) bound
  · have bound := others_mono (le_of_not_gt position)
    rw [← equal] at bound
    exact (not_le_of_gt after) bound

#print axioms smooth_cutoff_not_triangular
#print axioms smooth_target_not_nonprime

end OMA.S_mo_212985.ActualSmoothEndpoints
