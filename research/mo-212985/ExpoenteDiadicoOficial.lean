import PotenciasNoIntervaloPrimo

namespace OMA.S_mo_212985.IntervalPowers

open Progress

private theorem prefix_mono (first : ℤ) (first_pos : 0 ≤ first) (f : ℤ → Prop)
    [DecidablePred f] : Monotone (fun n : ℤ => ∑ z ∈ (Finset.Icc first n).filter f, z) := by
  intro a b order
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro z hz
    obtain ⟨range, keep⟩ := Finset.mem_filter.mp hz
    obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp range
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨lo, hi.trans order⟩, keep⟩
  · intro z hz _
    have lo := (Finset.mem_Icc.mp (Finset.mem_filter.mp hz).1).1
    omega

private theorem prime_mod_six {q : ℕ} (prime : q.Prime) (large : 3 < q) :
    q % 6 = 1 ∨ q % 6 = 5 := by
  have h2 : ¬ 2 ∣ q := by
    intro h
    rcases (Nat.dvd_prime prime).mp h with h | h <;> omega
  have h3 : ¬ 3 ∣ q := by
    intro h
    rcases (Nat.dvd_prime prime).mp h with h | h <;> omega
  omega

private theorem six_step_bound (a : ℕ) (alo : 3 ≤ a) (amod : a % 6 = 0) :
    primes ((a+6 : ℕ) : ℤ) ≤ primes (a : ℤ) + (2*(a : ℤ)+6) := by
  let f : ℤ → Prop := fun z => z.toNat.Prime
  let left := (Finset.Icc 2 (a : ℤ)).filter f
  let right := (Finset.Ioc (a : ℤ) ((a : ℤ)+6)).filter f
  have disjoint : Disjoint left right := by
    rw [Finset.disjoint_left]
    intro z zl zr
    have hi := (Finset.mem_Icc.mp (Finset.mem_filter.mp zl).1).2
    have lo := (Finset.mem_Ioc.mp (Finset.mem_filter.mp zr).1).1
    omega
  have hsplit : (Finset.Icc 2 ((a : ℤ)+6)).filter f = left ∪ right := by
    ext z
    simp only [left, right, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]
    have alo' : (3 : ℤ) ≤ a := by exact_mod_cast alo
    constructor
    · rintro ⟨⟨lo,hi⟩, keep⟩
      rcases le_or_gt z (a : ℤ) with le | gt
      · exact Or.inl ⟨⟨lo,le⟩, keep⟩
      · exact Or.inr ⟨⟨gt,hi⟩, keep⟩
    · rintro (⟨⟨lo,hi⟩,keep⟩ | ⟨⟨lo,hi⟩,keep⟩) <;> exact ⟨⟨by omega,by omega⟩,keep⟩
  have budget : ∑ z ∈ right, z ≤ (a : ℤ)+1+((a : ℤ)+5) := by
    have subs : right ⊆ ({(a : ℤ)+1,(a : ℤ)+5} : Finset ℤ) := by
      intro z hz
      obtain ⟨range, prime⟩ := Finset.mem_filter.mp hz
      obtain ⟨lo,hi⟩ := Finset.mem_Ioc.mp range
      have qlarge : 3 < z.toNat := by omega
      have rem := prime_mod_six prime qlarge
      have zcast : (z.toNat : ℤ) = z := Int.toNat_of_nonneg (by omega)
      have aZ : (a : ℤ) % 6 = 0 := by exact_mod_cast amod
      have zZ : z%6=1 ∨ z%6=5 := by
        rcases rem with h | h
        · left
          rw [← zcast]
          exact_mod_cast h
        · right
          rw [← zcast]
          exact_mod_cast h
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have sums := Finset.sum_le_sum_of_subset_of_nonneg subs (f:=fun z : ℤ => z) (by
      intro z hz _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      omega)
    simpa only [Finset.sum_insert (show (a : ℤ)+1 ∉ ({(a : ℤ)+5} : Finset ℤ) by simp),
      Finset.sum_singleton] using sums
  change ∑ z ∈ (Finset.Icc 2 ((a+6 : ℕ) : ℤ)).filter f, z ≤
    (∑ z ∈ left, z) + (2*(a : ℤ)+6)
  rw [Nat.cast_add, Nat.cast_ofNat, hsplit, Finset.sum_union disjoint]
  omega

private theorem wheel_anchor (k : ℕ) :
    let a : ℕ := 60 + 6*k
    4*(a : ℤ)+140 < total (a : ℤ) - 2*primes (a : ℤ) := by
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    let a := 60+6*k
    change 4*(a : ℤ)+140 < total (a : ℤ) - 2*primes (a : ℤ) at ih
    have asucc : 60+6*(k+1) = a+6 := by dsimp [a]; omega
    dsimp only
    rw [asucc]
    have step := six_step_bound a (by dsimp [a]; omega) (by dsimp [a]; omega)
    have dt : total ((a+6 : ℕ) : ℤ) = total (a : ℤ) + 6*(a : ℤ)+21 := by
      have first := twice_total a
      have second := twice_total (a+6)
      push_cast at second ⊢
      nlinarith only [first, second]
    have amin : 60 ≤ (a : ℤ) := by dsimp [a]; omega
    rw [dt]
    push_cast at step ⊢
    linarith only [ih, step, amin]

private theorem interval_sum_large (b : ℕ) (hb : 60 ≤ b) :
    128 < total (b : ℤ) - 2*primes (b : ℤ) := by
  let a := 60 + 6*((b-60)/6)
  have ab : a ≤ b := by dsimp [a]; omega
  have ba : b ≤ a+6 := by dsimp [a]; omega
  have ab' : (a : ℤ) ≤ (b : ℤ) := by exact_mod_cast ab
  have ba' : (b : ℤ) ≤ ((a+6 : ℕ) : ℤ) := by exact_mod_cast ba
  have totalMono : Monotone total := by
    unfold total
    simpa only [Finset.filter_true] using prefix_mono 1 (by decide) (fun _ => True)
  have primeMono : Monotone primes := prefix_mono 2 (by decide) (fun z => z.toNat.Prime)
  have t := totalMono ab'
  have p := primeMono ba'
  have base := wheel_anchor ((b-60)/6)
  change 4*(a : ℤ)+140 < total (a : ℤ) - 2*primes (a : ℤ) at base
  have step := six_step_bound a (by dsimp [a]; omega) (by dsimp [a]; omega)
  linarith only [t, p, base, step]

/-- A genuine dyadic interval sum has exponent 1 mod 4, at least 9. -/
theorem official_dyadic_prime_interval_large {t B p e : ℕ} (prime : p.Prime)
    (triangular_hit : total (t : ℤ) = primes (p : ℤ))
    (nonprime_hit : others (B : ℤ) = primes (p : ℤ))
    (dyadic : primes (p : ℤ) - primes (B : ℤ) = (2 : ℤ)^e) :
    9 ≤ e ∧ e % 4 = 1 := by
  by_cases Blarge : 60 ≤ B
  · have sumLarge := interval_sum_large B Blarge
    have powerLarge : 128 < (2 : ℤ)^e := by
      linarith only [sumLarge, partition (B : ℤ), nonprime_hit, dyadic]
    have eLarge : 7 < e := by
      by_contra! h
      have ub : (2 : ℤ)^e ≤ 2^7 := pow_le_pow_right₀ (by decide) h
      norm_num at ub
      omega
    rcases official_dyadic_prime_interval triangular_hit nonprime_hit dyadic with h | h | h <;>
      omega
  · have square : (2*(t : ℤ)+1)^2 = 8*primes (p : ℤ)+1 := by
      nlinarith only [twice_total t, triangular_hit]
    have ht := small_endpoint t B p (by omega) prime nonprime_hit square
    have value : primes (p : ℤ) = 28 := by
      rw [← triangular_hit, ht]
      decide
    have otherMono : Monotone others := prefix_mono 1 (by decide) (fun z => ¬z.toNat.Prime)
    have hB : B = 9 := by
      by_contra hn
      rcases (show B ≤ 8 ∨ 10 ≤ B by omega) with lo | hi
      · have small := otherMono (show (B : ℤ) ≤ 8 by exact_mod_cast lo)
        rw [nonprime_hit, value, show others 8 = 19 by decide] at small
        omega
      · have large := otherMono (show 10 ≤ (B : ℤ) by exact_mod_cast hi)
        rw [nonprime_hit, value, show others 10 = 38 by decide] at large
        omega
    rw [value, hB, show primes ((9 : ℕ) : ℤ) = 17 by decide] at dyadic
    cases e with
    | zero => norm_num at dyadic
    | succ e =>
      rw [pow_succ] at dyadic
      omega

#print axioms official_dyadic_prime_interval_large

end OMA.S_mo_212985.IntervalPowers
