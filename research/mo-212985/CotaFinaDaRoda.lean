import BaseDaProva

namespace OMA.S_mo_212985.TerminalBound

open scoped BigOperators

private def addEligible (n : ℕ) (totals : ℕ × ℕ) : ℕ × ℕ :=
  if Nat.Coprime 2310 n then (totals.1 + 1, totals.2 + n) else totals

/-- Count and sum of the positive integers at most `n` coprime to `2310`. -/
private def wheelMoments : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | n + 1 => addEligible (n + 1) (wheelMoments n)

private theorem moments_shift (q r : ℕ) :
    wheelMoments (2310 * q + r) =
      ((wheelMoments (2310 * q)).1 + (wheelMoments r).1,
        (wheelMoments (2310 * q)).2 + 2310 * q * (wheelMoments r).1 + (wheelMoments r).2) := by
  induction r with
  | zero => simp [wheelMoments]
  | succ r ih =>
    have eligible : Nat.Coprime 2310 (2310 * q + r + 1) ↔ Nat.Coprime 2310 (r + 1) := by
      rw [show 2310 * q + r + 1 = (r + 1) + 2310 * q by omega, Nat.coprime_add_mul_left_right]
    rw [show 2310 * q + (r + 1) = (2310 * q + r) + 1 by omega]
    simp only [wheelMoments, ih, addEligible, eligible]
    split
    all_goals simp only
    all_goals
      congr 1
      all_goals ring

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem one_period : wheelMoments 2310 = (480, 554400) := by decide +kernel

private theorem moments_at_period (q : ℕ) :
    wheelMoments (2310 * q) = (480 * q, 554400 * q ^ 2) := by
  induction q with
  | zero => decide
  | succ q ih =>
    rw [show 2310 * (q + 1) = 2310 * q + 2310 by omega, moments_shift, ih, one_period]
    congr 1
    all_goals ring

private abbrev withinBounds (r : ℕ) (totals : ℕ × ℕ) : Prop :=
  77 * totals.1 ≤ 16 * r + 231 ∧ 77 * totals.2 ≤ 8 * r ^ 2 + 231 * r

private def checkPrefixes : ℕ → ℕ → ℕ × ℕ → Bool
  | 0, r, totals => decide (withinBounds r totals)
  | fuel + 1, r, totals =>
      decide (withinBounds r totals) && checkPrefixes fuel (r + 1) (addEligible (r + 1) totals)

private theorem checked_prefix {fuel r s : ℕ} (lo : r ≤ s) (hi : s ≤ r + fuel)
    (checked : checkPrefixes fuel r (wheelMoments r) = true) :
    withinBounds s (wheelMoments s) := by
  induction fuel generalizing r with
  | zero =>
    have hs : s = r := by omega
    subst s
    exact of_decide_eq_true checked
  | succ fuel ih =>
    rw [checkPrefixes, Bool.and_eq_true] at checked
    by_cases hs : s = r
    · subst s
      exact of_decide_eq_true checked.1
    · apply ih (r := r + 1) (by omega) (by omega)
      exact checked.2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem checked_period : checkPrefixes 2309 0 (wheelMoments 0) = true := by decide +kernel

private theorem wheel_moment_bound (n : ℕ) : 77 * (wheelMoments n).2 ≤ 8 * n ^ 2 + 231 * n := by
  let q := n / 2310
  let r := n % 2310
  have hn : 2310 * q + r = n := by dsimp [q, r]; omega
  have hr : r ≤ 2309 := by dsimp [r]; omega
  obtain ⟨hCount, hSum⟩ := checked_prefix (Nat.zero_le r) (by simpa using hr) checked_period
  have hOffset := Nat.mul_le_mul_left (2310 * q) hCount
  calc
    77 * (wheelMoments n).2 = 77 * (554400 * q ^ 2 + 2310 * q * (wheelMoments r).1 + (wheelMoments r).2) := by
      rw [← hn, moments_shift, moments_at_period]
    _ ≤ 8 * (2310 * q + r) ^ 2 + 231 * (2310 * q + r) := by
      nlinarith only [hOffset, hSum]
    _ = 8 * n ^ 2 + 231 * n := by rw [hn]

private theorem prime_step (n : ℕ) (hn : 2 ≤ n) :
    Progress.primes (↑(n + 1) : ℤ) = Progress.primes (n : ℤ) +
      (if (n + 1).Prime then (↑(n + 1) : ℤ) else 0) := by
  have segment : Finset.Icc (2 : ℤ) (↑(n + 1) : ℤ) =
      insert (↑(n + 1) : ℤ) (Finset.Icc 2 (n : ℤ)) := by
    ext z
    simp only [Finset.mem_Icc, Finset.mem_insert, Nat.cast_succ]
    omega
  have notMem : (↑(n + 1) : ℤ) ∉ (Finset.Icc 2 (n : ℤ)).filter (fun z => z.toNat.Prime) := by
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.cast_succ]
    omega
  unfold Progress.primes
  rw [segment, Finset.filter_insert]
  by_cases hp : (n + 1).Prime
  · simp only [Int.toNat_natCast, hp, if_true, Finset.sum_insert notMem, add_comm]
  · simp [hp]

private theorem eligible_of_prime {n : ℕ} (hn : 11 < n) (hp : n.Prime) : Nat.Coprime 2310 n := by
  apply Nat.Coprime.symm
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  have hd' : n ∣ 2 * 3 * 5 * 7 * 11 := hd
  simp only [hp.dvd_mul, or_assoc, Nat.dvd_prime_two_le (by decide : (2 : ℕ).Prime) hp.two_le,
    Nat.dvd_prime_two_le (by decide : (3 : ℕ).Prime) hp.two_le,
    Nat.dvd_prime_two_le (by decide : (5 : ℕ).Prime) hp.two_le,
    Nat.dvd_prime_two_le (by decide : (7 : ℕ).Prime) hp.two_le,
    Nat.dvd_prime_two_le (by decide : (11 : ℕ).Prime) hp.two_le] at hd'
  rcases hd' with h | h | h | h | h <;> omega

private theorem primes_le_moment (n : ℕ) (hn : 11 ≤ n) :
    Progress.primes (n : ℤ) ≤ 28 + ((wheelMoments n).2 : ℤ) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have hbase : Progress.primes 11 = 28 := by decide +kernel
    change Progress.primes 11 ≤ 28 + ((wheelMoments 11).2 : ℤ)
    rw [hbase]
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  | succ n hn ih =>
    rw [prime_step n (by omega), wheelMoments]
    by_cases hp : (n + 1).Prime
    · have he : Nat.Coprime 2310 (n + 1) := eligible_of_prime (by omega) hp
      rw [if_pos hp]
      unfold addEligible
      rw [if_pos he]
      simp only [Nat.cast_add]
      linarith only [ih]
    · simp only [hp, if_false, add_zero]
      unfold addEligible
      split
      · simp only [Nat.cast_add]
        have hn' : (0 : ℤ) ≤ ((n + 1 : ℕ) : ℤ) := by positivity
        simp only [Nat.cast_add] at hn'
        linarith only [ih, hn']
      · exact ih

/-- The prime prefix sum bound from the wheel of modulus `2310`, for `n ≥ 1000`. -/
theorem wheel_bound_1000 (n : ℕ) (hn : 1000 ≤ n) :
    250 * Progress.primes (n : ℤ) ≤ 27 * (n : ℤ) ^ 2 := by
  have hWheel : 77 * ((wheelMoments n).2 : ℤ) ≤ 8 * (n : ℤ) ^ 2 + 231 * (n : ℤ) := by
    exact_mod_cast wheel_moment_bound n
  have hPrime := primes_le_moment n (by omega)
  have hMin : (1000 : ℤ) ≤ n := by exact_mod_cast hn
  have hQuad := mul_nonneg (sub_nonneg.mpr hMin) (Nat.cast_nonneg n : (0 : ℤ) ≤ n)
  nlinarith only [hWheel, hPrime, hMin, hQuad]

/-- The full prime-sum estimate before absorbing the wheel's linear remainder. -/
theorem wheel_mass_bound (n : ℕ) (hn : 11 ≤ n) :
    77 * Progress.primes (n : ℤ) ≤ 2156 + 8 * (n : ℤ) ^ 2 + 231 * (n : ℤ) := by
  have hWheel : 77 * ((wheelMoments n).2 : ℤ) ≤ 8 * (n : ℤ) ^ 2 + 231 * (n : ℤ) := by
    exact_mod_cast wheel_moment_bound n
  linarith only [primes_le_moment n hn, hWheel]

end OMA.S_mo_212985.TerminalBound

#print axioms OMA.S_mo_212985.TerminalBound.wheel_bound_1000
#print axioms OMA.S_mo_212985.TerminalBound.wheel_mass_bound
