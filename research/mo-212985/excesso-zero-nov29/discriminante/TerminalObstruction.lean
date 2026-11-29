import AuditBeyondSixthRounded

namespace OMA.S_mo_212985.TerminalObstruction

open OMA.S_mo_212985.Progress

/-- A finite check that a shifted prefix discriminant is a nonsquare modulo m. -/
def Obstructs (Y q m : ℕ) : Prop :=
  0 < m ∧ (8 * Y + 1) % m = (8 * q) % m ∧
    ∀ r : Fin m, (r.val * r.val) % m ≠ (8 * q) % m

instance (Y q m : ℕ) : Decidable (Obstructs Y q m) := by
  unfold Obstructs
  infer_instance

theorem triangular_discriminant {Y : ℕ} (h : (Y : ℤ) ∈ integerSums) :
    ∃ s : ℕ, s * s = 8 * Y + 1 := by
  obtain ⟨n, hn⟩ := h
  change total n = (Y : ℤ) at hn
  by_cases hn0 : 0 ≤ n
  · have ht := twice_total n.toNat
    rw [Int.toNat_of_nonneg hn0, hn] at ht
    refine ⟨2 * n.toNat + 1, ?_⟩
    zify
    rw [Int.toNat_of_nonneg hn0]
    nlinarith
  · have hn1 : n < 1 := by omega
    simp [total, Finset.Icc_eq_empty_of_lt hn1] at hn
    have hz : Y = 0 := by omega
    exact ⟨1, by simp [hz]⟩

theorem exclusion {Y q m : ℕ} (certificate : Obstructs Y q m) : (Y : ℤ) ∉ integerSums := by
  intro hit
  obtain ⟨s, hs⟩ := triangular_discriminant hit
  apply certificate.2.2 ⟨s % m, Nat.mod_lt _ certificate.1⟩
  change ((s % m) * (s % m)) % m = (8 * q) % m
  rw [← Nat.mul_mod, hs, certificate.2.1]

/-- Only the case above the existing formal bound requires further input. -/
theorem uniqueness_of_remaining_witnesses
    (remaining : ∀ Y : ℕ, 210306232365867099 < Y →
      (Y : ℤ) ∈ nonprimeSums → (Y : ℤ) ∈ primeSums → ∃ q m, Obstructs Y q m) :
    integerSums ∩ nonprimeSums ∩ primeSums = {28} := by
  ext x
  constructor
  · intro hx
    by_cases low : x ≤ 210306232365867099
    · have mem : x ∈ (integerSums ∩ nonprimeSums ∩ primeSums) ∩
          Set.Iic (210306232365867099 : ℤ) := ⟨hx, low⟩
      rwa [LowerFactors.Range.AfterSixthExtension.certified_rounded_bound] at mem
    · have hx0 : 0 ≤ x := by omega
      have hcast : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hx0
      have ha : x.toNat > 210306232365867099 := by omega
      obtain ⟨q, m, cert⟩ := remaining x.toNat ha (hcast.symm ▸ hx.1.2) (hcast.symm ▸ hx.2)
      exact ((exclusion cert) (hcast.symm ▸ hx.1.1)).elim
  · intro hx
    have hx28 : x = 28 := hx
    exact hx28.symm ▸ witness

/-- Entries are the value, the removed summand and the detecting modulus.
For 5 the auxiliary value 1 gives the direct reduction modulo 3. -/
def certificates : List (ℕ × ℕ × ℕ) :=
  [(5, 1, 3), (71208, 947, 11), (74139, 971, 5), (9260197734, 482539, 17),
   (12374540078, 561173, 101), (7574780746329, 15592793, 281), (11101148723618, 18991033, 157),
   (102581905748236, 59735029, 131), (3325997869054417, 357198949, 5),
   (2886018916559052244845, 388702976957, 13), (46437379006448216748610, 1600816664599, 113),
   (120197329614203475099994, 2597969646731, 5)]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem valid_certificates : ∀ e ∈ certificates, Obstructs e.1 e.2.1 e.2.2 := by decide

/-- For membership in this finite catalog only the input values are assumed. -/
theorem catalog (Y : ℕ) (listed : Y = 28 ∨ ∃ e ∈ certificates, Y = e.1) :
    ((Y : ℤ) ∈ integerSums ∩ nonprimeSums ∩ primeSums) ↔ Y = 28 := by
  constructor
  · intro hit
    rcases listed with at28 | ⟨e, he, rfl⟩
    · exact at28
    · exact ((exclusion (valid_certificates e he)) hit.1.1).elim
  · rintro rfl
    exact witness

#print axioms catalog
#print axioms exclusion
#print axioms uniqueness_of_remaining_witnesses

end OMA.S_mo_212985.TerminalObstruction
