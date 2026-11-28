import CotaFinaDaRoda

namespace OMA.S_mo_212985.PrefixRank

open scoped BigOperators

/-- Equality of products of nonnegative powers determines all three exponents. -/
def IndependentThree (u y z : ℕ) : Prop :=
  ∀ {i j k i' j' k' : ℕ}, u ^ i * y ^ j * z ^ k = u ^ i' * y ^ j' * z ^ k' →
    i = i' ∧ j = j' ∧ k = k'

/-- Equality of products of nonnegative powers determines all four exponents. -/
def IndependentFour (u y z w : ℕ) : Prop :=
  ∀ {i j k d i' j' k' d' : ℕ},
    u ^ i * y ^ j * z ^ k * w ^ d = u ^ i' * y ^ j' * z ^ k' * w ^ d' →
    i = i' ∧ j = j' ∧ k = k' ∧ d = d'

private theorem valuation_three {u y z : ℕ} (hu : u ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (r i j k : ℕ) :
    (u ^ i * y ^ j * z ^ k).factorization r =
      i * u.factorization r + j * y.factorization r + k * z.factorization r := by
  rw [Nat.factorization_mul (mul_ne_zero (pow_ne_zero i hu) (pow_ne_zero j hy)) (pow_ne_zero k hz),
    Nat.factorization_mul (pow_ne_zero i hu) (pow_ne_zero j hy)]
  simp [Finsupp.add_apply, Finsupp.smul_apply]

private theorem missing_factor {r u y : ℕ} (hr : r.Prime) (dvd : r ∣ u) (cp : u.Coprime y) :
    y.factorization r = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  intro other
  exact Nat.not_coprime_of_dvd_of_dvd hr.one_lt dvd other cp

private theorem reverse_exponent_order {b v S T i j : ℕ} (hST : S ≤ T) (hv : 0 < v)
    (balance : b * S + v * i = b * T + v * j) : j ≤ i := by
  have comparison := Nat.mul_le_mul_left b hST
  exact Nat.le_of_mul_le_mul_left (by omega) hv

/-- A common positive multiplier preserves independence of three pairwise
coprime integers greater than one. -/
theorem scaled_triple_independent {g q a c : ℕ} (hg : 0 < g) (hq : 1 < q)
    (ha : 1 < a) (hc : 1 < c) (qa : q.Coprime a) (qc : q.Coprime c) (ac : a.Coprime c) :
    IndependentThree (g * q) (g * a) (g * c) := by
  intro i j k i' j' k' equality
  have g0 : g ≠ 0 := hg.ne'
  have q0 : q ≠ 0 := by omega
  have a0 : a ≠ 0 := by omega
  have c0 : c ≠ 0 := by omega
  obtain ⟨r, rp, rd⟩ := Nat.exists_prime_and_dvd (n := q) (by omega)
  obtain ⟨s, sp, sd⟩ := Nat.exists_prime_and_dvd (n := a) (by omega)
  obtain ⟨v, vp, vd⟩ := Nat.exists_prime_and_dvd (n := c) (by omega)
  have allValuations (p : ℕ) :
      g.factorization p * (i + j + k) + q.factorization p * i
        + a.factorization p * j + c.factorization p * k =
      g.factorization p * (i' + j' + k') + q.factorization p * i'
        + a.factorization p * j' + c.factorization p * k' := by
    have h := congrArg (fun n : ℕ => n.factorization p) equality
    rw [valuation_three (mul_ne_zero g0 q0) (mul_ne_zero g0 a0) (mul_ne_zero g0 c0),
      valuation_three (mul_ne_zero g0 q0) (mul_ne_zero g0 a0) (mul_ne_zero g0 c0)] at h
    simp only [Nat.factorization_mul g0 q0, Nat.factorization_mul g0 a0,
      Nat.factorization_mul g0 c0, Finsupp.add_apply] at h
    ring_nf at h ⊢
    exact h
  have first : g.factorization r * (i + j + k) + q.factorization r * i =
      g.factorization r * (i' + j' + k') + q.factorization r * i' := by
    simpa only [missing_factor rp rd qa, missing_factor rp rd qc, zero_mul, add_zero] using allValuations r
  have second : g.factorization s * (i + j + k) + a.factorization s * j =
      g.factorization s * (i' + j' + k') + a.factorization s * j' := by
    simpa only [missing_factor sp sd qa.symm, missing_factor sp sd ac, zero_mul, add_zero] using allValuations s
  have third : g.factorization v * (i + j + k) + c.factorization v * k =
      g.factorization v * (i' + j' + k') + c.factorization v * k' := by
    simpa only [missing_factor vp vd qc.symm, missing_factor vp vd ac.symm, zero_mul, add_zero] using allValuations v
  have rv := rp.factorization_pos_of_dvd q0 rd
  have sv := sp.factorization_pos_of_dvd a0 sd
  have vv := vp.factorization_pos_of_dvd c0 vd
  rcases le_total (i + j + k) (i' + j' + k') with h | h
  · have hi := reverse_exponent_order h rv first
    have hj := reverse_exponent_order h sv second
    have hk := reverse_exponent_order h vv third
    omega
  · have hi := reverse_exponent_order h rv first.symm
    have hj := reverse_exponent_order h sv second.symm
    have hk := reverse_exponent_order h vv third.symm
    omega

/-- A prime divisor present only in the new integer determines its exponent. -/
theorem independent_four_of_prime {u y z w p : ℕ} (first : IndependentThree u y z)
    (hu : 0 < u) (hy : 0 < y) (hz : 0 < z) (hw : 0 < w)
    (pp : p.Prime) (pd : p ∣ w) (pu : ¬p ∣ u) (py : ¬p ∣ y) (pz : ¬p ∣ z) :
    IndependentFour u y z w := by
  intro i j k d i' j' k' d' equality
  have valuation (m n k r : ℕ) :
      (u ^ m * y ^ n * z ^ k * w ^ r).factorization p = r * w.factorization p := by
    have nonzero : u ^ m * y ^ n * z ^ k ≠ 0 := by positivity
    rw [Nat.factorization_mul nonzero (pow_ne_zero _ hw.ne'), Finsupp.add_apply,
      valuation_three hu.ne' hy.ne' hz.ne']
    simp [Finsupp.smul_apply, Nat.factorization_eq_zero_of_not_dvd pu,
      Nat.factorization_eq_zero_of_not_dvd py, Nat.factorization_eq_zero_of_not_dvd pz]
  have same := congrArg (fun n : ℕ => n.factorization p) equality
  rw [valuation, valuation] at same
  have hd : d = d' := Nat.eq_of_mul_eq_mul_right (pp.factorization_pos_of_dvd hw.ne' pd) same
  rw [← hd] at equality
  have rest := Nat.eq_of_mul_eq_mul_right (pow_pos hw d) equality
  obtain ⟨hi, hj, hk⟩ := first rest
  exact ⟨hi, hj, hk, hd⟩

theorem scaled_quadruple_independent {g q a c w p : ℕ} (hg : 0 < g) (hq : 1 < q)
    (ha : 1 < a) (hc : 1 < c) (qa : q.Coprime a) (qc : q.Coprime c) (ac : a.Coprime c)
    (hw : 0 < w) (pp : p.Prime) (pd : p ∣ w) (pq : ¬p ∣ g * q)
    (pa : ¬p ∣ g * a) (pc : ¬p ∣ g * c) : IndependentFour (g * q) (g * a) (g * c) w :=
  independent_four_of_prime (scaled_triple_independent hg hq ha hc qa qc ac)
    (by positivity) (by positivity) (by positivity) hw pp pd pq pa pc

open Progress

private theorem primes_nonneg (n : ℕ) : 0 ≤ primes (n : ℤ) := by
  unfold primes
  exact Finset.sum_nonneg (fun _ h => le_trans (by decide) (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).1)

private theorem total_nonneg (n : ℕ) : 0 ≤ total (n : ℤ) := by
  unfold total
  exact Finset.sum_nonneg (fun _ h => le_trans (by decide) (Finset.mem_Icc.mp h).1)

private theorem prime_sum_increases {b p : ℕ} (hp : p.Prime) (hbp : b < p) :
    primes (b : ℤ) < primes (p : ℤ) := by
  let s := (Finset.Icc 2 (b : ℤ)).filter (fun z : ℤ => z.toNat.Prime)
  let v := (Finset.Icc 2 (p : ℤ)).filter (fun z : ℤ => z.toNat.Prime)
  have fresh : (p : ℤ) ∉ s := by
    intro h
    have hi := (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).2
    omega
  have subset : insert (p : ℤ) s ⊆ v := by
    intro z h
    rcases Finset.mem_insert.mp h with rfl | mem
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by exact_mod_cast hp.two_le, le_rfl⟩, by simpa⟩
    · obtain ⟨⟨lo, hi⟩, prime⟩ := (Finset.mem_filter.mp mem).imp_left Finset.mem_Icc.mp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨lo, by omega⟩, prime⟩
  have comp := Finset.sum_le_sum_of_subset_of_nonneg (f := fun z : ℤ => z) subset
    (fun _ hz _ => le_trans (by decide : (0 : ℤ) ≤ 2) (Finset.mem_Icc.mp (Finset.mem_filter.mp hz).1).1)
  rw [Finset.sum_insert fresh] at comp
  change (p : ℤ) + primes (b : ℤ) ≤ primes (p : ℤ) at comp
  have := hp.two_le
  omega

private theorem twice_total_nat (n : ℕ) : 2 * (total (n : ℤ)).toNat = n * (n + 1) := by
  exact_mod_cast (show (2 : ℤ) * (↑(total (n : ℤ)).toNat) = (n : ℤ) * (n + 1) by
    rw [Int.toNat_of_nonneg (total_nonneg n)]
    exact twice_total n)

private theorem distance_factor {b t : ℕ} (hit : total (t : ℤ) = others (b : ℤ)) :
    2 * primes (b : ℤ) = ((b : ℤ) - t) * (b + (t : ℤ) + 1) := by
  nlinarith only [twice_total b, twice_total t, partition (b : ℤ), hit]

private theorem not_dvd_of_pos_lt {p n : ℕ} (h0 : 0 < n) (h : n < p) : ¬p ∣ n :=
  fun d => (not_le_of_gt h) (Nat.le_of_dvd h0 d)

/-- At a common value, the sums `P(b), P(p), T(b), T(p)` are independent
when the reduced denominator exceeds one and the terminal prime exceeds `b+t+1`. -/
theorem prefix_sums_independent_of_separated {b t p : ℕ} (pp : p.Prime)
    (ht : total (t : ℤ) = primes (p : ℤ)) (hb : total (t : ℤ) = others (b : ℤ))
    (separated : b + t + 1 < p)
    (den : 1 < (primes (b : ℤ)).toNat / ((primes (b : ℤ)).toNat.gcd (primes (p : ℤ)).toNat)) :
    IndependentFour (primes (b : ℤ)).toNat (primes (p : ℤ)).toNat (total (b : ℤ)).toNat
      (total (p : ℤ)).toNat := by
  let u := (primes (b : ℤ)).toNat
  let y := (primes (p : ℤ)).toNat
  let z := (total (b : ℤ)).toNat
  let w := (total (p : ℤ)).toNat
  let g := u.gcd y
  let q := u / g
  let a := y / g
  let c := a + q
  change 1 < q at den
  have uCast : (u : ℤ) = primes (b : ℤ) := Int.toNat_of_nonneg (primes_nonneg b)
  have yCast : (y : ℤ) = primes (p : ℤ) := Int.toNat_of_nonneg (primes_nonneg p)
  have zCast : (z : ℤ) = total (b : ℤ) := Int.toNat_of_nonneg (total_nonneg b)
  have order : u < y := by
    exact_mod_cast (show (u : ℤ) < (y : ℤ) by
      rw [uCast, yCast]
      exact prime_sum_increases pp (by omega))
  have u0 : 0 < u := by
    by_contra! zero
    have hz : u = 0 := by omega
    simp [q, hz] at den
  have g0 : 0 < g := Nat.gcd_pos_of_pos_left y u0
  have prodU : g * q = u := Nat.mul_div_cancel' (Nat.gcd_dvd_left u y)
  have prodY : g * a = y := Nat.mul_div_cancel' (Nat.gcd_dvd_right u y)
  have prodZ : g * c = z := by
    have zz : z = u + y := by
      exact_mod_cast (show (z : ℤ) = (u : ℤ) + (y : ℤ) by
        rw [zCast, uCast, yCast]
        linarith only [partition (b : ℤ), ht, hb])
    unfold c
    rw [Nat.mul_add, prodY, prodU, zz, add_comm]
  have greater : q < a := by
    by_contra! bad
    have h := Nat.mul_le_mul_left g bad
    omega
  have qa : q.Coprime a := Nat.coprime_div_gcd_div_gcd g0
  have qc : q.Coprime c := Nat.coprime_add_self_right.mpr qa
  have ac : a.Coprime c := Nat.coprime_self_add_right.mpr qa.symm
  have factor := distance_factor hb
  have tPos : 0 < t := by
    have target := twice_total_nat t
    rw [ht] at target
    change 2 * y = _ at target
    by_contra! bad
    have ht0 : t = 0 := by omega
    simp [ht0] at target
    omega
  have tb : t < b := by
    by_contra! bad
    have nonpos : ((b : ℤ) - t) * (b + (t : ℤ) + 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by omega) (by positivity)
    have pos : 0 < (u : ℤ) := by exact_mod_cast u0
    linarith only [uCast, factor, nonpos, pos]
  have twoU : 2 * u = (b - t) * (b + t + 1) := by
    exact_mod_cast (show (2 : ℤ) * u = (↑(b - t) : ℤ) * (↑(b + t + 1) : ℤ) by
      rw [uCast, Nat.cast_sub tb.le]
      push_cast
      exact factor)
  have pu : ¬p ∣ u := by
    intro d
    have f : ¬p ∣ (b - t) * (b + t + 1) := pp.not_dvd_mul
      (not_dvd_of_pos_lt (by omega) (by omega)) (not_dvd_of_pos_lt (by omega) separated)
    exact f (twoU ▸ dvd_mul_of_dvd_right d 2)
  have py : ¬p ∣ y := by
    have eq := twice_total_nat t
    rw [ht] at eq
    change 2 * y = _ at eq
    intro d
    have f : ¬p ∣ t * (t + 1) := pp.not_dvd_mul
      (not_dvd_of_pos_lt tPos (by omega)) (not_dvd_of_pos_lt (by omega) (by omega))
    exact f (eq ▸ dvd_mul_of_dvd_right d 2)
  have pz : ¬p ∣ z := by
    intro d
    have f : ¬p ∣ b * (b + 1) := pp.not_dvd_mul
      (not_dvd_of_pos_lt (by omega) (by omega)) (not_dvd_of_pos_lt (by omega) (by omega))
    exact f (twice_total_nat b ▸ dvd_mul_of_dvd_right d 2)
  have wEq : 2 * w = p * (p + 1) := twice_total_nat p
  have pw : p ∣ w := by
    have d : p ∣ 2 * w := by rw [wEq]; exact dvd_mul_right _ _
    exact (pp.dvd_mul.mp d).resolve_left (not_dvd_of_pos_lt (by decide) (by omega))
  have w0 : 0 < w := by
    have mult : 0 < p * (p + 1) := Nat.mul_pos pp.pos (Nat.succ_pos p)
    by_contra! hn
    have wz : w = 0 := by omega
    rw [wz] at wEq
    exact mult.ne' wEq.symm
  change IndependentFour u y z w
  rw [← prodU, ← prodY, ← prodZ]
  exact scaled_quadruple_independent g0 den (by omega) (by dsimp [c]; omega) qa qc ac w0 pp pw
    (prodU ▸ pu) (prodY ▸ py) (prodZ ▸ pz)

private theorem le_of_nonneg_squares {x y : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  simpa only [abs_of_nonneg hx, abs_of_nonneg hy] using sq_le_sq.mp h

/-- The wheel bound alone gives the separation needed at every `p ≥ 2000`. -/
theorem prefix_indices_separated {b t p : ℕ} (large : 2000 ≤ p)
    (ht : total (t : ℤ) = primes (p : ℤ)) (hb : total (t : ℤ) = others (b : ℤ)) : b + t + 1 < p := by
  by_cases small : b < 1000
  · have tb : t ≤ b := by
      by_contra! bad
      have negative : ((b : ℤ) - t) * (b + (t : ℤ) + 1) < 0 :=
        mul_neg_of_neg_of_pos (by omega) (by positivity)
      linarith only [negative, distance_factor hb, primes_nonneg b]
    omega
  · have pbound := TerminalBound.wheel_bound_1000 p (by omega)
    have bbound := TerminalBound.wheel_bound_1000 b (by omega)
    have tSq : (100 * (t : ℤ)) ^ 2 ≤ (47 * (p : ℤ)) ^ 2 := by
      nlinarith only [pbound, twice_total t, ht, Int.natCast_nonneg t, sq_nonneg (p : ℤ)]
    have bSq : (40 * (b : ℤ)) ^ 2 ≤ (21 * (p : ℤ)) ^ 2 := by
      nlinarith only [pbound, bbound, twice_total b, partition (b : ℤ), ht, hb,
        Int.natCast_nonneg b, sq_nonneg (p : ℤ)]
    have tBound := le_of_nonneg_squares (by positivity) (by positivity) tSq
    have bBound := le_of_nonneg_squares (by positivity) (by positivity) bSq
    omega

/-- The fifth sum `C(p)` is determined by `T(p)=P(p)+C(p)`. The four
listed sums already have multiplicative rank at least four. -/
theorem prefix_sums_independent_large {b t p : ℕ} (pp : p.Prime) (large : 2000 ≤ p)
    (ht : total (t : ℤ) = primes (p : ℤ)) (hb : total (t : ℤ) = others (b : ℤ))
    (den : 1 < (primes (b : ℤ)).toNat / ((primes (b : ℤ)).toNat.gcd (primes (p : ℤ)).toNat)) :
    IndependentFour (primes (b : ℤ)).toNat (primes (p : ℤ)).toNat (total (b : ℤ)).toNat
      (total (p : ℤ)).toNat :=
  prefix_sums_independent_of_separated pp ht hb (prefix_indices_separated large ht hb) den

end OMA.S_mo_212985.PrefixRank

#print axioms OMA.S_mo_212985.PrefixRank.scaled_triple_independent
#print axioms OMA.S_mo_212985.PrefixRank.independent_four_of_prime
#print axioms OMA.S_mo_212985.PrefixRank.scaled_quadruple_independent
#print axioms OMA.S_mo_212985.PrefixRank.prefix_sums_independent_of_separated
#print axioms OMA.S_mo_212985.PrefixRank.prefix_sums_independent_large
