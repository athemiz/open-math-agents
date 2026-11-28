import RestoNoUltimoPrimo
import Mathlib.NumberTheory.Real.Irrational

namespace OMA.S_mo_212985.RadicalPhase

open Progress TwoSquareTest

/-- Difference of the real inverse triangular indices at two integer levels. -/
noncomputable def gap (y u : ℤ) : ℝ :=
  (Real.sqrt ((8*(y+u)+1 : ℤ) : ℝ) - Real.sqrt ((8*y+1 : ℤ) : ℝ))/2

private theorem squareTest_of_rat_root {y : ℤ} {r : ℚ}
    (hr : (r:ℝ)^2 = ((8*y+1 : ℤ):ℝ)) : squareTest y := by
  have sqQ : IsSquare ((8*y+1 : ℤ):ℚ) := by
    apply (isSquare_iff_exists_sq _).mpr
    exact ⟨r, by exact_mod_cast hr.symm⟩
  obtain ⟨n, hn⟩ := (isSquare_iff_exists_sq _).mp (Rat.isSquare_intCast_iff.mp sqQ)
  exact ⟨n.natAbs, by rw [Int.natCast_natAbs, sq_abs, ← hn]⟩

/-- A nonzero rational difference of the two square roots forces both
discriminants to be integer squares. The strict positivity of u is essential. -/
theorem rational_gap_iff {y u : ℤ} (hy : 0 ≤ y) (hu : 0 < u) :
    (∃ r : ℚ, (r:ℝ) = gap y u) ↔ squareTest y ∧ squareTest (y+u) := by
  let a := Real.sqrt ((8*y+1 : ℤ):ℝ)
  let b := Real.sqrt ((8*(y+u)+1 : ℤ):ℝ)
  have aa : a^2 = ((8*y+1 : ℤ):ℝ) := Real.sq_sqrt (by exact_mod_cast (show 0 ≤ 8*y+1 by omega))
  have bb : b^2 = ((8*(y+u)+1 : ℤ):ℝ) :=
    Real.sq_sqrt (by exact_mod_cast (show 0 ≤ 8*(y+u)+1 by omega))
  change (∃ r : ℚ, (r:ℝ) = (b-a)/2) ↔ _
  constructor
  · rintro ⟨r, root⟩
    have diff : b = a+2*(r:ℝ) := by linarith
    have rn : (r:ℝ) ≠ 0 := by
      intro zero
      rw [zero] at diff
      have eq : b = a := by linarith
      rw [eq, aa] at bb
      have equal : 8*y+1 = 8*(y+u)+1 := by exact_mod_cast bb
      omega
    let s : ℚ := (2*(u:ℚ)-r^2)/r
    have sa : (s:ℝ) = a := by
      dsimp [s]
      push_cast
      apply (div_eq_iff rn).mpr
      rw [diff] at bb
      push_cast at aa bb
      nlinarith only [aa, bb]
    have sb : ((s+2*r:ℚ):ℝ) = b := by push_cast; rw [sa, diff]
    exact ⟨squareTest_of_rat_root (sa ▸ aa), squareTest_of_rat_root (sb ▸ bb)⟩
  · rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
    have am : a = (m:ℝ) := by
      dsimp [a]
      rw [← hm, Int.cast_pow, Real.sqrt_sq (by positivity)]
      norm_cast
    have bn : b = (n:ℝ) := by
      dsimp [b]
      rw [← hn, Int.cast_pow, Real.sqrt_sq (by positivity)]
      norm_cast
    refine ⟨((n:ℚ)-m)/2, ?_⟩
    rw [am,bn]
    push_cast
    rfl

private theorem odd_discriminant_root {y : ℤ} {n : ℕ} (hn : (n:ℤ)^2=8*y+1) : Odd n := by
  rcases Nat.even_or_odd n with ⟨m,hm⟩ | odd
  · rw [hm] at hn
    push_cast at hn
    have dvd : (2:ℤ) ∣ 8*y+1 := ⟨2*(m:ℤ)^2, by nlinarith only [hn]⟩
    omega
  · exact odd

/-- No nonintegral rational can occur as this gap at integral input heights. -/
theorem rational_gap_iff_integral {y u : ℤ} (hy : 0 ≤ y) (hu : 0 < u) :
    (∃ r : ℚ, (r:ℝ) = gap y u) ↔ ∃ k : ℤ, (k:ℝ) = gap y u := by
  constructor
  · intro rational
    obtain ⟨⟨m,hm⟩,⟨n,hn⟩⟩ := (rational_gap_iff hy hu).mp rational
    obtain ⟨i,hi⟩ := odd_discriminant_root hm
    obtain ⟨j,hj⟩ := odd_discriminant_root hn
    refine ⟨(j:ℤ)-i,?_⟩
    unfold gap
    rw [← hn, ← hm]
    push_cast
    rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity), hi, hj]
    push_cast
    ring
  · rintro ⟨k,hk⟩
    exact ⟨k, by exact_mod_cast hk⟩

private theorem lower_prime_sum_pos {y : ℤ} (hy : 2 ≤ y) : 0 < primes (endpoint y) := by
  have reaches : y ≤ others (endpoint y) := by
    unfold endpoint
    exact Nat.find_spec (p := fun n : ℕ => y ≤ others n) _
  have two : 2 ≤ endpoint y := by
    by_contra! small
    interval_cases e : endpoint y
    · have zero : others (0:ℕ) = 0 := by decide
      omega
    · have one : others (1:ℕ) = 1 := by decide
      omega
  have mem : (2:ℤ) ∈ (Finset.Icc 2 (endpoint y : ℤ)).filter (fun z => z.toNat.Prime) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by exact_mod_cast two⟩, by decide⟩
  have bound : (2:ℤ) ≤ primes (endpoint y) := by
    apply Finset.single_le_sum (f := fun z : ℤ => z) _ mem
    intro z hz
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hz).1).1
    omega
  omega

/-- For the official problem the real gap is rational exactly at the prime
prefixes that pass both square tests. -/
theorem terminal_rational_gap (p : ℕ) (hp : p.Prime) :
    (∃ r : ℚ, (r:ℝ) = gap (primes p) (primes (endpoint (primes p)))) ↔
      squareTest (primes p) ∧ squareTest (primes p + primes (endpoint (primes p))) := by
  have h := TerminalRemainder.positive_prefix p hp
  have two : (2:ℤ) ≤ primes p := (by exact_mod_cast hp.two_le : (2:ℤ) ≤ p).trans h
  exact rational_gap_iff (by omega) (lower_prime_sum_pos two)

/-- The original set equality is equivalent to irrationality at every other
prime prefix, with no size cutoff or unproved arithmetic hypotheses. -/
theorem conjecture_iff_irrational :
    integerSums ∩ nonprimeSums ∩ primeSums = {28} ↔
      ∀ p : ℕ, p.Prime → primes p ≠ 28 →
        Irrational (gap (primes p) (primes (endpoint (primes p)))) := by
  rw [one_prime_two_squares]
  constructor
  · intro H p hp ne rational
    obtain ⟨a,b⟩ := (terminal_rational_gap p hp).mp rational
    exact ne (H p hp a b)
  · intro H p hp a b
    by_contra ne
    exact H p hp ne ((terminal_rational_gap p hp).mpr ⟨a,b⟩)

end OMA.S_mo_212985.RadicalPhase

#print axioms OMA.S_mo_212985.RadicalPhase.conjecture_iff_irrational
#print axioms OMA.S_mo_212985.RadicalPhase.rational_gap_iff_integral
