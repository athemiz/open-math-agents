import BaseDaProva

namespace OMA.S_mo_212985.TwoSquareTest

open Progress

private theorem nonprime_mono : Monotone others := by
  intro a b h
  unfold others
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro z hz
    obtain ⟨mem, composite⟩ := Finset.mem_filter.mp hz
    obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp mem
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨lo, hi.trans h⟩, composite⟩
  · intro z hz _
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hz).1).1
    omega

private theorem term_bound (n : ℕ) (hn : 0<n) (hc : ¬n.Prime) : (n : ℤ) ≤ others n := by
  apply Finset.single_le_sum (f := fun z : ℤ => z)
  · intro z hz
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hz).1).1
    omega
  · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, by simpa using hc⟩

private theorem reaches (y : ℤ) : ∃ n : ℕ, y ≤ others n := by
  let n := 2*(y.toNat+2)
  have c : ¬n.Prime := Nat.not_prime_mul (by decide) (by omega)
  have h := term_bound n (by dsimp [n]; omega) c
  exact ⟨n, le_trans (by dsimp [n]; omega) h⟩

/-- First nonprime-prefix index whose sum reaches the target. -/
noncomputable def endpoint (y : ℤ) : ℕ := Nat.find (reaches y)

private theorem prime_plateau (n : ℕ) (hp : (n+1).Prime) :
    others (n+1 : ℕ) = others n := by
  unfold others
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext z
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.cast_add, Nat.cast_one]
  constructor
  · rintro ⟨⟨lo, hi⟩, hc⟩
    refine ⟨⟨lo, ?_⟩, hc⟩
    by_contra! bad
    have eq : z.toNat=n+1 := by omega
    exact hc (eq ▸ hp)
  · rintro ⟨⟨lo, hi⟩, hc⟩
    exact ⟨⟨lo, by omega⟩, hc⟩

private theorem positive_prime_prefix (p : ℕ) (hp : p.Prime) : 0<primes p := by
  have mem : (p : ℤ) ∈ (Finset.Icc 2 (p:ℤ)).filter (fun z => z.toNat.Prime) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by exact_mod_cast hp.two_le, le_rfl⟩,
      by simpa using hp⟩
  have bound : (p : ℤ) ≤ primes p := by
    apply Finset.single_le_sum (f := fun z : ℤ => z) _ mem
    intro z hz
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hz).1).1
    omega
  have := hp.two_le
  omega

private theorem triangle_increasing : StrictMono (fun n : ℕ => total (n : ℤ)) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have hs := twice_total (n+1)
  push_cast at hs ⊢
  nlinarith only [hs, twice_total n, Nat.cast_nonneg (α := ℤ) n]

private theorem endpoint_data {y : ℤ} (hy : 0<y) :
    ∃ n : ℕ, endpoint y=n+1 ∧ ¬(n+1).Prime ∧
      total n < y+primes (endpoint y) ∧ y+primes (endpoint y) ≤ total (n+1 : ℕ) := by
  have upper : y ≤ others (endpoint y) := Nat.find_spec (reaches y)
  cases hB : endpoint y with
  | zero =>
    rw [hB] at upper
    have zero : others (0 : ℕ) = 0 := by decide
    omega
  | succ n =>
    have hn : n < Nat.find (reaches y) := by change n < endpoint y; omega
    have lower : others n < y := lt_of_not_ge (Nat.find_min (reaches y) hn)
    have un := upper
    rw [hB] at un
    have hc : ¬(n+1).Prime := by
      intro hp
      rw [prime_plateau n hp] at un
      omega
    have same : primes (n+1 : ℕ) = primes n := by
      unfold primes
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext z
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.cast_add, Nat.cast_one]
      constructor
      · rintro ⟨⟨lo, hi⟩, hp⟩
        refine ⟨⟨lo, ?_⟩, hp⟩
        by_contra! bad
        have eq : z.toNat=n+1 := by omega
        exact hc (eq ▸ hp)
      · rintro ⟨⟨lo, hi⟩, hp⟩
        exact ⟨⟨lo, by omega⟩, hp⟩
    have pa := partition (n : ℤ)
    have pb := partition ((n+1 : ℕ) : ℤ)
    refine ⟨n, rfl, hc, ?_, ?_⟩ <;> omega

def squareTest (y : ℤ) : Prop := ∃ r : ℕ, (r : ℤ)^2=8*y+1

private theorem square_iff_triangle (y : ℤ) :
    squareTest y ↔ ∃ n : ℕ, total n=y := by
  constructor
  · rintro ⟨r, hr⟩
    rcases Nat.even_or_odd r with ⟨a, ha⟩ | ⟨a, ha⟩
    · rw [ha] at hr
      push_cast at hr
      have bad : 2 ∣ (8*y+1) := ⟨2*(a:ℤ)^2, by nlinarith only [hr]⟩
      omega
    · refine ⟨a, ?_⟩
      rw [ha] at hr
      push_cast at hr
      nlinarith only [hr, twice_total a]
  · rintro ⟨n, rfl⟩
    refine ⟨2*n+1, ?_⟩
    push_cast
    nlinarith only [twice_total n]

/-- Inverting the nonprime prefix turns exact membership into a single square test. -/
theorem second_square {y : ℤ} (hy : 0<y) :
    squareTest (y+primes (endpoint y)) ↔ others (endpoint y)=y := by
  obtain ⟨n, eq, _, lower, upper⟩ := endpoint_data hy
  have part := partition ((endpoint y : ℕ) : ℤ)
  rw [square_iff_triangle]
  constructor
  · rintro ⟨t, ht⟩
    have ht1 : n<t := by
      by_contra! bad
      have := triangle_increasing.monotone bad
      change total t ≤ total n at this
      omega
    have ht2 : t≤n+1 := by
      by_contra! bad
      have := triangle_increasing bad
      change total (n+1 : ℕ) < total t at this
      omega
    have same : t=endpoint y := by omega
    rw [same] at ht
    omega
  · intro he
    exact ⟨endpoint y, by omega⟩

/-- The official conjecture is exactly the exclusion of two simultaneous
    integer squares for each prime prefix of value different from 28. -/
theorem one_prime_two_squares :
    integerSums ∩ nonprimeSums ∩ primeSums = {28} ↔
      ∀ p : ℕ, p.Prime → squareTest (primes p) →
        squareTest (primes p + primes (endpoint (primes p))) → primes p=28 := by
  constructor
  · intro all p hp first second
    obtain ⟨t, ht⟩ := (square_iff_triangle _).mp first
    have pos := positive_prime_prefix p hp
    have hc := (second_square pos).mp second
    obtain ⟨n, hB, np, _, _⟩ := endpoint_data pos
    have bnp : ¬(endpoint (primes p)).Prime := hB ▸ np
    have mem : primes p ∈ integerSums ∩ nonprimeSums ∩ primeSums :=
      ⟨⟨⟨(t:ℤ), ht⟩, ⟨(endpoint (primes p) : ℤ), by simpa using bnp, hc.symm⟩⟩,
       ⟨(p:ℤ), by simpa using hp, rfl⟩⟩
    rw [all] at mem
    exact Set.mem_singleton_iff.mp mem
  · intro exclude
    apply criterion.mpr
    intro t b p _ hp factors root
    have ht : total t=primes p := by nlinarith only [twice_total t, root]
    have hb : others b=primes p := by
      nlinarith only [partition (b:ℤ), twice_total b, twice_total t, factors, ht]
    have leB : endpoint (primes p) ≤ b := Nat.find_min' (reaches _) hb.ge
    have mono := nonprime_mono (show ((endpoint (primes p) : ℕ) : ℤ) ≤ b by exact_mod_cast leB)
    have lower : primes p ≤ others (endpoint (primes p)) := Nat.find_spec (reaches _)
    have exactB : others (endpoint (primes p))=primes p := by omega
    have val := exclude p hp ((square_iff_triangle _).mpr ⟨t, ht⟩)
      ((second_square (positive_prime_prefix p hp)).mpr exactB)
    have hz : ((t:ℤ)-7)*(t+8 : ℤ)=0 := by nlinarith only [twice_total t, ht, val]
    rcases mul_eq_zero.mp hz with z | z <;> omega

end OMA.S_mo_212985.TwoSquareTest

#print axioms OMA.S_mo_212985.TwoSquareTest.one_prime_two_squares
