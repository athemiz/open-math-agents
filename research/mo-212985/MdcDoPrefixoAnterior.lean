import BaseDaProva

namespace OMA.S_mo_212985.PreviousPrefixCofactors

open Progress

/-- The gcd with the predecessor is determined by the last step. -/
theorem gcd_before_jump {g : ℕ} {s p W : ℤ}
    (odd_g : Odd g) (divides : (g : ℤ) ∣ s)
    (identity : 8 * W = s ^ 2 - (8 * p + 1)) :
    Int.gcd ((g : ℤ) ^ 2) W = Int.gcd ((g : ℤ) ^ 2) (8 * p + 1) := by
  have copN : (g ^ 2).Coprime 8 := by
    simpa using (odd_g.coprime_two_right.pow_left 2).pow_right 3
  have copI : Int.gcd ((g : ℤ) ^ 2) 8 = 1 := by
    exact_mod_cast copN.gcd_eq_one
  calc
    _ = Int.gcd ((g : ℤ) ^ 2) (8 * W) :=
      (Int.gcd_mul_right_right_of_gcd_eq_one copI).symm
    _ = Int.gcd ((g : ℤ) ^ 2) (s ^ 2 - (8 * p + 1)) := by rw [identity]
    _ = _ := Int.gcd_sub_left_right_of_dvd _ (pow_dvd_pow_of_dvd divides 2)

/-- Cancel the part of a divisor already accounted for by one factor. -/
private theorem div_gcd_dvd_right {a b c : ℕ} (ha : 0 < a) (h : a ∣ b * c) :
    a / a.gcd b ∣ c := by
  have step := Nat.dvd_gcd_mul_iff_dvd_mul.mpr h
  have eq : a.gcd b * (a / a.gcd b) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  nth_rw 1 [← eq] at step
  exact Nat.dvd_of_mul_dvd_mul_left (Nat.gcd_pos_of_pos_left b ha) step

/-- A common gcd identity transfers the unaccounted part to either cofactor. -/
theorem divisibility_of_cofactors {a U W F : ℕ} (ha : 0 < a) (divides : a ∣ U)
    (same : a.gcd W = a.gcd F) :
    a / a.gcd F ∣ U / U.gcd W ∧ a / a.gcd (U / U.gcd W) ∣ F := by
  let R := U / U.gcd W
  have eq : U.gcd W * R = U := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hW : a ∣ W * R :=
    (eq.symm ▸ divides).trans (Nat.mul_dvd_mul_right (Nat.gcd_dvd_right _ _) R)
  have hF : a ∣ F * R := by
    apply Nat.dvd_gcd_mul_iff_dvd_mul.mp
    rw [← same]
    exact Nat.dvd_gcd_mul_iff_dvd_mul.mpr hW
  exact ⟨div_gcd_dvd_right ha hF, div_gcd_dvd_right ha (by simpa [mul_comm] using hF)⟩

private theorem prime_step {p : ℕ} (hp : p.Prime) :
    primes (p : ℤ) = primes ((p - 1 : ℕ) : ℤ) + p := by
  have segment : Finset.Icc (2 : ℤ) (p : ℤ) =
      insert (p : ℤ) (Finset.Icc 2 ((p - 1 : ℕ) : ℤ)) := by
    have := hp.two_le
    ext z
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have absent : (p : ℤ) ∉ (Finset.Icc 2 ((p - 1 : ℕ) : ℤ)).filter
      (fun z => z.toNat.Prime) := by
    have := hp.two_le
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  unfold primes
  rw [segment, Finset.filter_insert]
  simp only [Int.toNat_natCast, hp, if_true, Finset.sum_insert absent, add_comm]

/-- At a genuine triangular prime prefix, any odd divisor of its center
gives the exact gcd of its square with the preceding prime prefix. -/
theorem prime_prefix_gcd {g t p : ℕ} (hp : p.Prime) (odd_g : Odd g)
    (gd : g ∣ 2 * t + 1) (hit : total (t : ℤ) = primes (p : ℤ)) :
    Int.gcd ((g : ℤ) ^ 2) (primes ((p - 1 : ℕ) : ℤ)) =
      Int.gcd ((g : ℤ) ^ 2) (8 * (p : ℤ) + 1) := by
  apply gcd_before_jump (s := 2 * (t : ℤ) + 1) odd_g
  · exact_mod_cast gd
  · nlinarith only [hit, prime_step hp, twice_total t]

private theorem prime_sum_nonneg (p : ℕ) : 0 ≤ primes (p : ℤ) := by
  apply Finset.sum_nonneg
  intro z hz
  have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hz).1).1
  omega

/-- Both exact cofactor divisibilities for a triple coincidence of the official sums. -/
theorem previous_cofactor_of_hit {t B p : ℕ} (hp : p.Prime) (htB : t ≤ B)
    (triangular_hit : total (t : ℤ) = primes (p : ℤ))
    (nonprime_hit : others (B : ℤ) = primes (p : ℤ)) :
    let g := (B - t).gcd (B + t + 1)
    let U := (primes (B : ℤ)).toNat
    let W := (primes ((p - 1 : ℕ) : ℤ)).toNat
    let F := 8 * p + 1
    let R := U / U.gcd W
    g ^ 2 / (g ^ 2).gcd F ∣ R ∧ g ^ 2 / (g ^ 2).gcd R ∣ F := by
  let h := B - t
  let J := B + t + 1
  let g := h.gcd J
  let U := (primes (B : ℤ)).toNat
  let W := (primes ((p - 1 : ℕ) : ℤ)).toNat
  let F := 8 * p + 1
  change g ^ 2 / (g ^ 2).gcd F ∣ U / U.gcd W ∧ g ^ 2 / (g ^ 2).gcd (U / U.gcd W) ∣ F
  have gh : g ∣ h := Nat.gcd_dvd_left _ _
  have gJ : g ∣ J := Nat.gcd_dvd_right _ _
  have gcenter : g ∣ 2 * t + 1 := by
    have step := Nat.dvd_sub gJ gh
    convert step using 1
    dsimp [h, J]
    omega
  have odd_g : Odd g := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    rintro hd
    have bad := hd.trans gcenter
    omega
  have hU : (U : ℤ) = primes (B : ℤ) := Int.toNat_of_nonneg (prime_sum_nonneg B)
  have hW : (W : ℤ) = primes ((p - 1 : ℕ) : ℤ) := Int.toNat_of_nonneg (prime_sum_nonneg (p - 1))
  have factor : h * J = 2 * U := by
    apply Int.ofNat_inj.mp
    push_cast
    rw [hU]
    dsimp [h, J]
    rw [Int.natCast_sub htB]
    nlinarith only [twice_total t, twice_total B, partition (B : ℤ), triangular_hit, nonprime_hit]
  have gu : g ^ 2 ∣ U := by
    have gd := Nat.mul_dvd_mul gh gJ
    rw [← pow_two, factor] at gd
    exact ((odd_g.coprime_two_right).pow_left 2).dvd_of_dvd_mul_left gd
  have exact_gcd := prime_prefix_gcd hp odd_g gcenter triangular_hit
  rw [← hW] at exact_gcd
  have gF : (g ^ 2).gcd W = (g ^ 2).gcd F := by
    dsimp [F]
    exact_mod_cast exact_gcd
  obtain ⟨k, hk⟩ := odd_g
  have pos : 0 < g := by omega
  exact divisibility_of_cofactors (pow_pos pos 2) gu gF

#print axioms gcd_before_jump
#print axioms divisibility_of_cofactors
#print axioms prime_prefix_gcd
#print axioms previous_cofactor_of_hit

end OMA.S_mo_212985.PreviousPrefixCofactors
