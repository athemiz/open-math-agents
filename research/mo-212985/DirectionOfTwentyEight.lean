import CotaPonderadaDosPrimos

namespace OMA.S_mo_212985.DirectionOfTwentyEight

open Progress

private def wheel (n : ℤ) : ℤ :=
  let q := n / 6
  let r := n % 6
  6 * q ^ 2 + (if 1 ≤ r then 6 * q + 1 else 0) + (if 5 ≤ r then 6 * q + 5 else 0)

private theorem wheel_at (q : ℤ) {r : ℤ} (hr₀ : 0 ≤ r) (hr₆ : r < 6) :
    wheel (6 * q + r) =
      6 * q ^ 2 + (if 1 ≤ r then 6 * q + 1 else 0) + (if 5 ≤ r then 6 * q + 5 else 0) := by
  have div_eq : (6 * q + r) / 6 = q := by omega
  have mod_eq : (6 * q + r) % 6 = r := by omega
  simp only [wheel, div_eq, mod_eq]

private theorem wheel_step (n : ℤ) :
    wheel (n + 1) = wheel n + (if (n + 1) % 6 = 1 ∨ (n + 1) % 6 = 5 then n + 1 else 0) := by
  have step (q r : ℤ) (hr₀ : 0 ≤ r) (hr₆ : r < 6) :
      wheel (6 * q + r + 1) = wheel (6 * q + r) +
        (if (6 * q + r + 1) % 6 = 1 ∨ (6 * q + r + 1) % 6 = 5 then 6 * q + r + 1 else 0) := by
    rw [wheel_at q hr₀ hr₆]
    by_cases h : r = 5
    · subst r
      rw [show 6 * q + 5 + 1 = 6 * (q + 1) + 0 by ring,
        wheel_at (q + 1) (r := 0) (by decide) (by decide),
        show (6 * (q + 1) + 0) % 6 = 0 by omega]
      norm_num
      ring
    · have hr' : r + 1 < 6 := by omega
      rw [show 6 * q + r + 1 = 6 * q + (r + 1) by ring,
        wheel_at q (by omega) hr', show (6 * q + (r + 1)) % 6 = r + 1 by omega]
      interval_cases r <;> norm_num
  have hn : n = 6 * (n / 6) + n % 6 := by omega
  simpa only [← hn] using step (n / 6) (n % 6) (by omega) (by omega)

private theorem wheel_bound (n : ℤ) (hn : 0 ≤ n) :
    6 * wheel n ≤ n ^ 2 + 4 * n + 6 := by
  have bound (q r : ℤ) (hq : 0 ≤ q) (hr₀ : 0 ≤ r) (hr₆ : r < 6) :
      6 * wheel (6 * q + r) ≤ (6 * q + r) ^ 2 + 4 * (6 * q + r) + 6 := by
    rw [wheel_at q hr₀ hr₆]
    interval_cases r <;> norm_num <;> nlinarith only [hq]
  have he : n = 6 * (n / 6) + n % 6 := by omega
  simpa only [← he] using bound (n / 6) (n % 6) (by omega) (by omega) (by omega)

private theorem prime_step (n : ℕ) :
    primes ((n + 1 : ℕ) : ℤ) = primes (n : ℤ) +
      (if (n + 1).Prime then ((n + 1 : ℕ) : ℤ) else 0) := by
  rw [TerminalPrimePower.primes_eq_sum_primesLE, TerminalPrimePower.primes_eq_sum_primesLE,
    Nat.primesLE_succ]
  by_cases hp : (n + 1).Prime
  · rw [if_pos hp, Finset.sum_insert (Nat.notMem_primesLE _), add_comm]
    rw [if_pos hp]
  · simp [hp]

private theorem prime_residue {n : ℕ} (hn : 3 < n) (hp : n.Prime) :
    (n : ℤ) % 6 = 1 ∨ (n : ℤ) % 6 = 5 := by
  have hodd : n % 2 = 1 := hp.mod_two_eq_one_iff_ne_two.mpr (by omega)
  have hthree : n % 3 ≠ 0 := by
    intro hz
    have hdiv : 3 ∣ n := Nat.dvd_of_mod_eq_zero hz
    rcases (Nat.dvd_prime hp).mp hdiv with h | h <;> omega
  have oddZ : (n : ℤ) % 2 = 1 := by exact_mod_cast hodd
  have threeZ : (n : ℤ) % 3 ≠ 0 := by exact_mod_cast hthree
  omega

private theorem prime_le_wheel (n : ℕ) (hn : 3 ≤ n) :
    primes (n : ℤ) ≤ 4 + wheel n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [prime_step n, Nat.cast_succ, wheel_step]
    by_cases hp : (n + 1).Prime
    · have he := prime_residue (n := n + 1) (by omega) hp
      rw [Nat.cast_succ] at he
      simp only [if_pos hp, if_pos he]
      omega
    · rw [if_neg hp]
      have hnonneg : 0 ≤ (if ((n : ℤ) + 1) % 6 = 1 ∨ ((n : ℤ) + 1) % 6 = 5
          then (n : ℤ) + 1 else 0) := by split <;> omega
      omega

/-- The sum of primes through `n`, bounded using the two coprime residues modulo six. -/
theorem prime_sum_bound (n : ℕ) (hn : 3 ≤ n) :
    6 * primes (n : ℤ) ≤ (n : ℤ) ^ 2 + 4 * n + 30 := by
  have hPrime := prime_le_wheel n hn
  have hWheel := wheel_bound (n : ℤ) (by positivity)
  linarith only [hPrime, hWheel]

/-- The lower coincidence on the odd-center direction through `28` has indices `7, 9`. -/
theorem unique_lower_direction {t B : ℕ}
    (hit : others (B : ℤ) = total (t : ℤ))
    (direction : 19 * (2 * (t : ℤ) + 1) = 15 * (2 * (B : ℤ) + 1)) : t = 7 ∧ B = 9 := by
  let m : ℤ := 4 * (2 * (B : ℤ) + 1) - 5 * (2 * (t : ℤ) + 1)
  have ht : 2 * (t : ℤ) + 1 = 15 * m := by dsimp [m]; omega
  have hB : 2 * (B : ℤ) + 1 = 19 * m := by dsimp [m]; omega
  have hT2 := congrArg (fun x : ℤ => x ^ 2) ht
  have hB2 := congrArg (fun x : ℤ => x ^ 2) hB
  have needed : primes (B : ℤ) = 17 * m ^ 2 := by
    nlinarith only [partition (B : ℤ), twice_total B, twice_total t, hit, hT2, hB2]
  have cases_m : m = 1 ∨ m = 3 ∨ 5 ≤ m := by omega
  rcases cases_m with h | h | h
  · omega
  · have h28 : B = 28 := by omega
    have actual : primes ((28 : ℕ) : ℤ) = 100 := by decide
    rw [h28, actual, h] at needed
    norm_num at needed
  · have bound := prime_sum_bound B (by omega)
    have key : 4 * (102 * m ^ 2 - ((B : ℤ) ^ 2 + 4 * B + 30)) =
        47 * (m - 5) ^ 2 + 356 * (m - 5) + 492 := by
      nlinarith only [hB, hB2]
    rw [needed] at bound
    nlinarith only [bound, key, h, sq_nonneg (m - 5)]

theorem lower_direction_iff {t B : ℕ} :
    (others (B : ℤ) = total (t : ℤ) ∧
      19 * (2 * (t : ℤ) + 1) = 15 * (2 * (B : ℤ) + 1)) ↔ t = 7 ∧ B = 9 := by
  constructor
  · rintro ⟨hit, direction⟩
    exact unique_lower_direction hit direction
  · rintro ⟨rfl, rfl⟩
    decide

theorem unique_lower_direction_int {t B : ℤ} (hB : 0 ≤ B)
    (hit : others B = total t)
    (direction : 19 * (2 * t + 1) = 15 * (2 * B + 1)) : t = 7 ∧ B = 9 := by
  have ht : 0 ≤ t := by omega
  have t_cast : (t.toNat : ℤ) = t := Int.toNat_of_nonneg ht
  have B_cast : (B.toNat : ℤ) = B := Int.toNat_of_nonneg hB
  obtain ⟨ht', hB'⟩ := unique_lower_direction (B := B.toNat) (t := t.toNat)
    (by simpa only [t_cast, B_cast] using hit) (by simpa only [t_cast, B_cast] using direction)
  omega

/-- The prime prefix on the odd-center direction through `28` has indices `7, 11`. -/
theorem unique_upper_direction {t p : ℕ}
    (hit : primes (p : ℤ) = total (t : ℤ))
    (direction : 23 * (2 * (t : ℤ) + 1) = 15 * (2 * (p : ℤ) + 1)) : t = 7 ∧ p = 11 := by
  let m : ℤ := 2 * (2 * (p : ℤ) + 1) - 3 * (2 * (t : ℤ) + 1)
  have ht : 2 * (t : ℤ) + 1 = 15 * m := by dsimp [m]; omega
  have hp : 2 * (p : ℤ) + 1 = 23 * m := by dsimp [m]; omega
  have hm : m = 1 ∨ 3 ≤ m := by omega
  rcases hm with h | h
  · omega
  · have hT2 := congrArg (fun x : ℤ => x ^ 2) ht
    have hp2 := congrArg (fun x : ℤ => x ^ 2) hp
    have needed : 8 * primes (p : ℤ) + 1 = 225 * m ^ 2 := by
      nlinarith only [twice_total t, hit, hT2]
    have bound := prime_sum_bound p (by omega)
    have key : 4 * (6 * primes (p : ℤ) - ((p : ℤ) ^ 2 + 4 * p + 30)) =
        146 * (m - 3) ^ 2 + 738 * (m - 3) + 784 := by
      nlinarith only [needed, hp, hp2]
    nlinarith only [bound, key, h, sq_nonneg (m - 3)]

theorem upper_direction_iff {t p : ℕ} :
    (primes (p : ℤ) = total (t : ℤ) ∧
      23 * (2 * (t : ℤ) + 1) = 15 * (2 * (p : ℤ) + 1)) ↔ t = 7 ∧ p = 11 := by
  constructor
  · rintro ⟨hit, direction⟩
    exact unique_upper_direction hit direction
  · rintro ⟨rfl, rfl⟩
    decide

theorem unique_upper_direction_int {t p : ℤ} (hp : 0 ≤ p)
    (hit : primes p = total t)
    (direction : 23 * (2 * t + 1) = 15 * (2 * p + 1)) : t = 7 ∧ p = 11 := by
  have ht : 0 ≤ t := by omega
  have t_cast : (t.toNat : ℤ) = t := Int.toNat_of_nonneg ht
  have p_cast : (p.toNat : ℤ) = p := Int.toNat_of_nonneg hp
  obtain ⟨ht', hp'⟩ := unique_upper_direction (p := p.toNat) (t := t.toNat)
    (by simpa only [t_cast, p_cast] using hit) (by simpa only [t_cast, p_cast] using direction)
  omega

#print axioms prime_sum_bound
#print axioms unique_lower_direction
#print axioms lower_direction_iff
#print axioms unique_lower_direction_int
#print axioms unique_upper_direction
#print axioms upper_direction_iff
#print axioms unique_upper_direction_int

end OMA.S_mo_212985.DirectionOfTwentyEight
