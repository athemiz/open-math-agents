import Mathlib.Tactic

namespace OMA.S_mo_212985.PrimePowerCells

/-- Every prime power dividing a pronic product divides one entire factor. -/
theorem adjacent_choice {q k t : ℕ} (hq : q.Prime)
    (h : q ^ k ∣ t * (t + 1)) : ∃ i ≤ 1, q ^ k ∣ t + i := by
  by_cases ht : q ∣ t
  · have hs : ¬q ∣ t + 1 := fun hs => hq.not_dvd_one ((Nat.dvd_add_iff_right ht).2 hs)
    exact ⟨0, by decide, by simpa using (hq.coprime_pow_of_not_dvd hs).symm.dvd_of_dvd_mul_right h⟩
  · exact ⟨1, by decide, (hq.coprime_pow_of_not_dvd ht).symm.dvd_of_dvd_mul_left h⟩

/-- A prime power shared by the two masses and an upper integer lies in one cell. -/
theorem shared_mass_cell {q k t B Y U m : ℕ} (hq : q.Prime)
    (ht : 2 * Y = t * (t + 1)) (hB : 2 * (Y + U) = B * (B + 1))
    (hm : q ^ k ∣ m) (hY : q ^ k ∣ 2 * Y) (hU : q ^ k ∣ 2 * U) :
    ∃ i ≤ 1, ∃ j ≤ 1, q ^ k ∣ Nat.gcd m (Nat.gcd (t + i) (B + j)) := by
  obtain ⟨i, hi, hti⟩ := adjacent_choice hq (ht ▸ hY)
  have hb : q ^ k ∣ B * (B + 1) := by
    rw [← hB, Nat.mul_add]
    exact dvd_add hY hU
  obtain ⟨j, hj, hbj⟩ := adjacent_choice hq hb
  exact ⟨i, hi, j, hj, Nat.dvd_gcd hm (Nat.dvd_gcd hti hbj)⟩

#print axioms shared_mass_cell

end OMA.S_mo_212985.PrimePowerCells
