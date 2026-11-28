import DiscrepanciaDaRoda

namespace OMA.S_mo_212985.TerminalBound

open scoped BigOperators

private def eligible (n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter (fun m => m.Coprime 210)

/-- The weights attached to the selected divisors of `m`. -/
def sieveWeight (D : Finset ℕ) (a : ℕ → ℤ) (m : ℕ) : ℚ :=
  ∑ d ∈ D, if d ∣ m then (a d : ℚ) else 0

/-- The nonnegative weighted square summed over the wheel survivors. -/
def sieveSquare (n : ℕ) (D : Finset ℕ) (a : ℕ → ℤ) : ℚ :=
  ∑ m ∈ eligible n, (m : ℚ) * sieveWeight D a m ^ 2

private def weightedMultiples (n l : ℕ) : ℚ :=
  ∑ m ∈ eligible n, if l ∣ m then (m : ℚ) else 0

/-- The coefficient of `(4/35) * n^2` in the sieve bound. -/
def sieveMain (D : Finset ℕ) (a : ℕ → ℤ) : ℚ :=
  ∑ d ∈ D, ∑ e ∈ D, (a d : ℚ) * (a e : ℚ) / (Nat.lcm d e : ℚ)

/-- The sum of the absolute values of the weights. -/
def sieveNorm (D : Finset ℕ) (a : ℕ → ℤ) : ℚ :=
  ∑ d ∈ D, |(a d : ℚ)|

private theorem primes_as_range (n : ℕ) :
    (Progress.primes (n : ℤ) : ℚ) =
      ∑ m ∈ Finset.range (n + 1), if m.Prime then (m : ℚ) else 0 := by
  rw [Progress.primes, Int.cast_sum, ← Finset.sum_filter]
  refine Finset.sum_bij' (fun z _ => z.toNat) (fun m _ => (m : ℤ)) ?_ ?_ ?_ ?_ ?_
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_Icc] at hz
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hz.2⟩
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_range] at hm
    simpa only [Finset.mem_filter, Finset.mem_Icc, Int.toNat_natCast] using
      (show ((2 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) ≤ (n : ℤ)) ∧ m.Prime from
        ⟨⟨by exact_mod_cast hm.2.two_le, by omega⟩, hm.2⟩)
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_Icc] at hz
    exact Int.toNat_of_nonneg (by omega)
  · intro m _
    simp
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_Icc] at hz
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]

private theorem prime_eligible {p : ℕ} (hp : p.Prime) (hsmall : 7 < p) :
    p.Coprime 210 := by
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  have hf : p ∣ 2 * 3 * 5 * 7 := hd
  simp only [hp.dvd_mul, or_assoc, Nat.dvd_prime_two_le (by decide : (2 : ℕ).Prime) hp.two_le,
    Nat.dvd_prime_two_le (by decide : (3 : ℕ).Prime) hp.two_le,
    Nat.dvd_prime_two_le (by decide : (5 : ℕ).Prime) hp.two_le,
    Nat.dvd_prime_two_le (by decide : (7 : ℕ).Prime) hp.two_le] at hf
  rcases hf with h | h | h | h <;> omega

private theorem weight_at_prime {D : Finset ℕ} {a : ℕ → ℤ} {p z : ℕ} {M : ℤ}
    (h₁ : 1 ∈ D) (ha : a 1 = M) (hD : ∀ d ∈ D, d ≤ z)
    (hp : p.Prime) (hpz : z < p) : sieveWeight D a p = (M : ℚ) := by
  unfold sieveWeight
  rw [Finset.sum_eq_single_of_mem 1 h₁]
  · simp [ha]
  · intro d hd hne
    have hn : ¬ d ∣ p := by
      intro h
      rcases (Nat.dvd_prime hp).mp h with con | heq
      · exact hne con
      · exact (not_le_of_gt hpz) (heq ▸ hD d hd)
    simp [hn]

private theorem sum_cutoff (z : ℕ) :
    (∑ m ∈ Finset.range (z + 1), (m : ℚ)) = (z : ℚ) * (z + 1) / 2 := by
  induction z with
  | zero => simp
  | succ z ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

/-- Every prime above the cutoff contributes its full value to the weighted square. -/
theorem prime_sum_le_sieve_square (n z : ℕ) (D : Finset ℕ) (a : ℕ → ℤ) (M : ℤ)
    (hz : 7 ≤ z) (h₁ : 1 ∈ D) (ha : a 1 = M) (hM : M ≠ 0)
    (hD : ∀ d ∈ D, d ≤ z) :
    (Progress.primes (n : ℤ) : ℚ) ≤
      (z : ℚ) * (z + 1) / 2 + sieveSquare n D a / (M : ℚ) ^ 2 := by
  have hMQ : (M : ℚ) ≠ 0 := by exact_mod_cast hM
  have hden : 0 < (M : ℚ) ^ 2 := sq_pos_of_ne_zero hMQ
  rw [primes_as_range]
  calc
    _ ≤ ∑ m ∈ Finset.range (n + 1),
        ((if m ≤ z then (m : ℚ) else 0) +
          (if m.Coprime 210 then (m : ℚ) * sieveWeight D a m ^ 2 / (M : ℚ) ^ 2 else 0)) := by
      apply Finset.sum_le_sum
      intro m _
      have hnonneg : 0 ≤ (m : ℚ) * sieveWeight D a m ^ 2 / (M : ℚ) ^ 2 := by positivity
      by_cases hp : m.Prime
      · rw [if_pos hp]
        by_cases hmz : m ≤ z
        · rw [if_pos hmz]
          split <;> linarith only [hnonneg]
        · have hlt : z < m := Nat.lt_of_not_ge hmz
          rw [if_neg hmz, if_pos (prime_eligible hp (lt_of_le_of_lt hz hlt)),
            weight_at_prime h₁ ha hD hp hlt, zero_add, mul_div_cancel_right₀ _ hden.ne']
      · rw [if_neg hp]
        exact add_nonneg (by split <;> positivity) (by split <;> first | exact hnonneg | norm_num)
    _ ≤ (z : ℚ) * (z + 1) / 2 + sieveSquare n D a / (M : ℚ) ^ 2 := by
      rw [Finset.sum_add_distrib]
      apply add_le_add
      · rw [← Finset.sum_filter]
        calc
          _ ≤ ∑ m ∈ Finset.range (z + 1), (m : ℚ) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro m hm
              have hmz := (Finset.mem_filter.mp hm).2
              exact Finset.mem_range.mpr (by omega)
            · intro m _ _
              positivity
          _ = _ := sum_cutoff z
      · rw [sieveSquare, Finset.sum_div, eligible, Finset.sum_filter]

private theorem weightedMultiples_eq (n l : ℕ) (hl : 0 < l) (hc : l.Coprime 210) :
    weightedMultiples n l = (l : ℚ) * (∑ m ∈ eligible (n / l), (m : ℚ)) := by
  rw [weightedMultiples, ← Finset.sum_filter, Finset.mul_sum]
  symm
  refine Finset.sum_bij' (fun q _ => l * q) (fun m _ => m / l) ?_ ?_ ?_ ?_ ?_
  · intro q hq
    simp only [eligible, Finset.mem_filter, Finset.mem_range] at hq ⊢
    have hle := (Nat.le_div_iff_mul_le hl).mp (show q ≤ n / l by omega)
    exact ⟨⟨by rw [mul_comm]; omega, Nat.coprime_mul_iff_left.mpr ⟨hc, hq.2⟩⟩, dvd_mul_right _ _⟩
  · intro m hm
    simp only [eligible, Finset.mem_filter, Finset.mem_range] at hm ⊢
    have hdiv := Nat.div_mul_cancel hm.2
    refine ⟨?_, ?_⟩
    · have hle : (m / l) * l ≤ n := by omega
      have hquot := (Nat.le_div_iff_mul_le hl).mpr hle
      omega
    have hmul : (m / l * l).Coprime 210 := by rw [hdiv]; exact hm.1.2
    exact (Nat.coprime_mul_iff_left.mp hmul).1
  · intro q _
    exact Nat.mul_div_cancel_left _ hl
  · intro m hm
    exact (Nat.mul_comm _ _).trans (Nat.div_mul_cancel (Finset.mem_filter.mp hm).2)
  · intro q _
    simp

private theorem sieveSquare_expand (n : ℕ) (D : Finset ℕ) (a : ℕ → ℤ) :
    sieveSquare n D a =
      ∑ d ∈ D, ∑ e ∈ D, (a d : ℚ) * (a e : ℚ) * weightedMultiples n (Nat.lcm d e) := by
  unfold sieveSquare
  calc
    _ = ∑ m ∈ eligible n, ∑ d ∈ D, ∑ e ∈ D,
        (a d : ℚ) * (a e : ℚ) * (if Nat.lcm d e ∣ m then (m : ℚ) else 0) := by
      simp_rw [sieveWeight, pow_two, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      apply Finset.sum_congr rfl
      intro d _
      apply Finset.sum_congr rfl
      intro e _
      by_cases hd : d ∣ m <;> by_cases he : e ∣ m <;> simp [Nat.lcm_dvd_iff, hd, he]
      ring
    _ = ∑ d ∈ D, ∑ m ∈ eligible n, ∑ e ∈ D,
        (a d : ℚ) * (a e : ℚ) * (if Nat.lcm d e ∣ m then (m : ℚ) else 0) := Finset.sum_comm
    _ = ∑ d ∈ D, ∑ e ∈ D, ∑ m ∈ eligible n,
        (a d : ℚ) * (a e : ℚ) * (if Nat.lcm d e ∣ m then (m : ℚ) else 0) := by
      apply Finset.sum_congr rfl
      intro d _
      exact Finset.sum_comm
    _ = _ := by simp only [weightedMultiples, Finset.mul_sum]

set_option maxHeartbeats 600000 in
/-- The discrepancy budget follows by applying the absolute-error estimate
to each pair of divisors, with its two signed weights. -/
theorem sieve_square_le_main (n : ℕ) (D : Finset ℕ) (a : ℕ → ℤ)
    (hD : ∀ d ∈ D, d.Coprime 210)
    (discrepancy : ∀ l : ℕ, 0 < l →
      |(l : ℚ) * (∑ m ∈ (Finset.range (n / l + 1)).filter (fun m => m.Coprime 210), (m : ℚ)) -
        (4 / 35 : ℚ) * (n : ℚ) ^ 2 / (l : ℚ)| ≤ 2 * (n : ℚ)) :
    sieveSquare n D a ≤ (4 / 35 : ℚ) * (n : ℚ) ^ 2 * sieveMain D a +
      2 * (n : ℚ) * sieveNorm D a ^ 2 := by
  rw [sieveSquare_expand]
  calc
    _ ≤ ∑ d ∈ D, ∑ e ∈ D,
        ((4 / 35 : ℚ) * (n : ℚ) ^ 2 * ((a d : ℚ) * (a e : ℚ) / (Nat.lcm d e : ℚ)) +
          (2 * (n : ℚ)) * (|(a d : ℚ)| * |(a e : ℚ)|)) := by
      apply Finset.sum_le_sum
      intro d hd
      apply Finset.sum_le_sum
      intro e he
      have dpos : 0 < d := by
        by_contra! h
        have hd0 : d = 0 := by omega
        have := hD d hd
        simp [hd0] at this
      have epos : 0 < e := by
        by_contra! h
        have he0 : e = 0 := by omega
        have := hD e he
        simp [he0] at this
      set l := Nat.lcm d e
      have lpos : 0 < l := Nat.lcm_pos dpos epos
      have lc : l.Coprime 210 := Nat.Coprime.of_dvd_left (Nat.lcm_dvd_mul d e)
        (Nat.coprime_mul_iff_left.mpr ⟨hD d hd, hD e he⟩)
      let c : ℚ := (4 / 35 : ℚ) * (n : ℚ) ^ 2 / (l : ℚ)
      let w : ℚ := (a d : ℚ) * (a e : ℚ)
      have hError : |weightedMultiples n l - c| ≤ 2 * (n : ℚ) := by
        rw [weightedMultiples_eq n l lpos lc]
        exact discrepancy l lpos
      calc
        w * weightedMultiples n l = w * c + w * (weightedMultiples n l - c) := by ring
        _ ≤ w * c + |w * (weightedMultiples n l - c)| := add_le_add le_rfl (le_abs_self _)
        _ ≤ w * c + |w| * (2 * (n : ℚ)) := by
          rw [abs_mul]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hError (abs_nonneg _))
        _ = _ := by dsimp [c, w]; rw [abs_mul]; ring
    _ = _ := by
      simp only [sieveMain, sieveNorm, pow_two, Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro d _
      apply Finset.sum_congr rfl
      intro e _
      rw [mul_comm |(a d : ℚ)| |(a e : ℚ)|]

/-- Prime prefix majorant for a square of additive divisor weights on the
wheel of modulus `210`, with a discrepancy budget of `2n` per modulus. -/
theorem prime_sum_le_weighted_sieve (n z : ℕ) (D : Finset ℕ) (a : ℕ → ℤ) (M : ℤ)
    (hz : 7 ≤ z) (h₁ : 1 ∈ D) (ha : a 1 = M) (hM : M ≠ 0)
    (hle : ∀ d ∈ D, d ≤ z) (hc : ∀ d ∈ D, d.Coprime 210)
    (discrepancy : ∀ l : ℕ, 0 < l →
      |(l : ℚ) * (∑ m ∈ (Finset.range (n / l + 1)).filter (fun m => m.Coprime 210), (m : ℚ)) -
        (4 / 35 : ℚ) * (n : ℚ) ^ 2 / (l : ℚ)| ≤ 2 * (n : ℚ)) :
    (Progress.primes (n : ℤ) : ℚ) ≤ (z : ℚ) * (z + 1) / 2 +
      ((4 / 35 : ℚ) * (n : ℚ) ^ 2 * sieveMain D a +
        2 * (n : ℚ) * sieveNorm D a ^ 2) / (M : ℚ) ^ 2 := by
  apply (prime_sum_le_sieve_square n z D a M hz h₁ ha hM hle).trans
  exact add_le_add le_rfl
    (div_le_div_of_nonneg_right (sieve_square_le_main n D a hc discrepancy) (sq_nonneg (M : ℚ)))

/-- The unconditional prime prefix majorant for the wheel of modulus `210`. -/
theorem prime_sum_le_weighted_wheel (n z : ℕ) (D : Finset ℕ) (a : ℕ → ℤ) (M : ℤ)
    (hz : 7 ≤ z) (h₁ : 1 ∈ D) (ha : a 1 = M) (hM : M ≠ 0)
    (hle : ∀ d ∈ D, d ≤ z) (hc : ∀ d ∈ D, d.Coprime 210) :
    (Progress.primes (n : ℤ) : ℚ) ≤ (z : ℚ) * (z + 1) / 2 +
      ((4 / 35 : ℚ) * (n : ℚ) ^ 2 * sieveMain D a +
        2 * (n : ℚ) * sieveNorm D a ^ 2) / (M : ℚ) ^ 2 :=
  prime_sum_le_weighted_sieve n z D a M hz h₁ ha hM hle hc fun l hl => by
    simpa only [Nat.cast_sum] using wheel_discrepancy_sum n l hl

end OMA.S_mo_212985.TerminalBound

#print axioms OMA.S_mo_212985.TerminalBound.prime_sum_le_weighted_wheel
