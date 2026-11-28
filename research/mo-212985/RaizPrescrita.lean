import RestoNoUltimoPrimo

namespace OMA.S_mo_212985.PrescribedRoot

open scoped BigOperators
open Progress TwoSquareTest

private theorem add_nonprime_below {a b : ℕ} (hab : a < b) (hb : ¬ b.Prime) :
    others (a : ℤ) + b ≤ others (b : ℤ) := by
  let s := (Finset.Icc 1 (a : ℤ)).filter (fun z : ℤ => ¬ z.toNat.Prime)
  let v := (Finset.Icc 1 (b : ℤ)).filter (fun z : ℤ => ¬ z.toNat.Prime)
  have fresh : (b : ℤ) ∉ s := by
    intro hs
    have hi := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).2
    omega
  have subset : insert (b : ℤ) s ⊆ v := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, by simpa using hb⟩
    · obtain ⟨⟨lo, hi⟩, nonprime⟩ := (Finset.mem_filter.mp hz).imp_left Finset.mem_Icc.mp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨lo, by omega⟩, nonprime⟩
  have comparison := Finset.sum_le_sum_of_subset_of_nonneg (f := fun z : ℤ => z) subset
    (fun z hz _ => le_trans (by decide : (0 : ℤ) ≤ 1) (Finset.mem_Icc.mp (Finset.mem_filter.mp hz).1).1)
  rw [Finset.sum_insert fresh] at comparison
  change (b : ℤ) + others (a : ℤ) ≤ others (b : ℤ) at comparison
  omega

private theorem even_nonprime_bound (t : ℕ) (ht : 1 ≤ t) :
    (t : ℤ) * (t + 1) - 1 ≤ others ((2 * t : ℕ) : ℤ) := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    have nonprime : ¬ (2 * (t + 1)).Prime := Nat.not_prime_mul (by decide) (by omega)
    have step := add_nonprime_below (a := 2 * t) (b := 2 * (t + 1)) (by omega) nonprime
    push_cast at step ih ⊢
    nlinarith only [step, ih]

private theorem total_positive {t : ℕ} (ht : 1 ≤ t) : 0 < total (t : ℤ) := by
  have ht' : (1 : ℤ) ≤ t := by exact_mod_cast ht
  nlinarith only [twice_total t, ht', sq_nonneg ((t : ℤ) - 1)]

/-- The nonprimes `1, 4, 6, …, 2*t` already reach the triangular target. -/
theorem endpoint_le_twice (t : ℕ) (ht : 1 ≤ t) : endpoint (total (t : ℤ)) ≤ 2 * t := by
  have reaches : total (t : ℤ) ≤ others ((2 * t : ℕ) : ℤ) := by
    have positive := total_positive ht
    have even := even_nonprime_bound t ht
    linarith only [twice_total t, even, (show (1 : ℤ) ≤ total (t : ℤ) by omega)]
  unfold endpoint
  exact Nat.find_min' _ reaches

private theorem endpoint_excess {y : ℤ} (hy : 0 < y) :
    0 ≤ others (endpoint y : ℤ) - y ∧ others (endpoint y : ℤ) - y < (endpoint y : ℤ) := by
  have above : y ≤ others (endpoint y : ℤ) := by
    unfold endpoint
    exact Nat.find_spec (p := fun b : ℕ => y ≤ others (b : ℤ)) _
  cases hb : endpoint y with
  | zero =>
    have zero : others (0 : ℤ) = 0 := by decide
    rw [hb, Nat.cast_zero, zero] at above
    omega
  | succ n =>
    have below : ¬ y ≤ others (n : ℤ) := by
      have lt : n < endpoint y := by omega
      unfold endpoint at lt
      exact Nat.find_min _ lt
    have ds := twice_total (n + 1)
    push_cast at ds
    have total_add : total ((n + 1 : ℕ) : ℤ) = total (n : ℤ) + ((n + 1 : ℕ) : ℤ) := by
      push_cast
      nlinarith only [ds, twice_total n]
    have step := LargeFactorCut.prime_increment_bounds n
    have bound : others ((n + 1 : ℕ) : ℤ) ≤ others (n : ℤ) + ((n + 1 : ℕ) : ℤ) := by
      linarith only [step.1, total_add, partition (n : ℤ), partition ((n + 1 : ℕ) : ℤ)]
    rw [hb] at above
    push_cast at above bound ⊢
    omega

/-- At a triangular target, the second hit is equivalent to the specified
residue of twice the prime sum at the first nonprime cutoff. -/
theorem prescribed_root_iff {y : ℤ} {t : ℕ} (ht : 1 ≤ t) (hit : total (t : ℤ) = y) :
    others (endpoint y : ℤ) = y ↔
      (2 * primes (endpoint y : ℤ)) ≡ ((endpoint y : ℤ) - t) ^ 2 [ZMOD 2 * (t : ℤ) + 1] := by
  let b := endpoint y
  let h : ℤ := (b : ℤ) - t
  let m : ℤ := 2 * (t : ℤ) + 1
  let e := others (b : ℤ) - y
  have b_le : b ≤ 2 * t := by simpa only [b, hit] using endpoint_le_twice t ht
  have b_lt : (b : ℤ) < m := by
    have hb : (b : ℤ) ≤ 2 * (t : ℤ) := by exact_mod_cast b_le
    dsimp [m]
    omega
  have hy : 0 < y := hit ▸ total_positive ht
  obtain ⟨he₀, he₁⟩ : 0 ≤ e ∧ e < (b : ℤ) := endpoint_excess hy
  have difference : h ^ 2 - 2 * primes (b : ℤ) = 2 * e - m * h := by
    dsimp [h, m, e]
    nlinarith only [partition (b : ℤ), twice_total b, twice_total t, hit]
  change others (b : ℤ) = y ↔ (2 * primes (b : ℤ)) ≡ h ^ 2 [ZMOD m]
  rw [Int.modEq_iff_dvd, difference]
  constructor
  · intro exactHit
    have hz : e = 0 := sub_eq_zero.mpr exactHit
    exact ⟨-h, by rw [hz]; ring⟩
  · intro divisible
    have twoDvd : m ∣ 2 * e := by
      have sum := Int.dvd_add divisible (Int.dvd_mul_right m h)
      rwa [sub_add_cancel] at sum
    have d : m ∣ e := by
      have sub := Int.dvd_sub (Int.dvd_mul_right m e) (dvd_mul_of_dvd_right twoDvd (t : ℤ))
      rwa [show m * e - (t : ℤ) * (2 * e) = e by dsimp [m]; ring] at sub
    by_contra different
    have positive : 0 < e := by dsimp [e] at he₀ ⊢; omega
    have tooLarge := Int.le_of_dvd positive d
    omega

theorem prescribed_root_at_prime {p t : ℕ} (hp : p.Prime) (hit : total (t : ℤ) = primes (p : ℤ)) :
    let b := endpoint (primes (p : ℤ))
    others (b : ℤ) = primes (p : ℤ) ↔
      (2 * primes (b : ℤ)) ≡ ((b : ℤ) - t) ^ 2 [ZMOD 2 * (t : ℤ) + 1] := by
  have ht : 1 ≤ t := by
    by_contra! zero
    have he : t = 0 := by omega
    have totalZero : total (0 : ℤ) = 0 := by decide
    have lower := TerminalRemainder.positive_prefix p hp
    have two := hp.two_le
    rw [he, Nat.cast_zero, totalZero] at hit
    omega
  exact prescribed_root_iff ht hit

end OMA.S_mo_212985.PrescribedRoot

#print axioms OMA.S_mo_212985.PrescribedRoot.endpoint_le_twice
#print axioms OMA.S_mo_212985.PrescribedRoot.prescribed_root_iff
#print axioms OMA.S_mo_212985.PrescribedRoot.prescribed_root_at_prime
