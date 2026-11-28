import DoisQuadradosPorPrimo
import CorteDoFatorMaior
import CotaFinaDaRoda

namespace OMA.S_mo_212985.TerminalRemainder

open Progress TwoSquareTest

private theorem total_step (n : ℕ) :
    total ((n + 1 : ℕ) : ℤ) = total n + (n : ℤ) + 1 := by
  have h := twice_total (n+1)
  push_cast at h ⊢
  nlinarith only [h, twice_total n]

private theorem triangle_reaches (y : ℤ) : ∃ n : ℕ, y ≤ total n := by
  refine ⟨y.toNat + 1, ?_⟩
  have ht := twice_total (y.toNat + 1)
  push_cast at ht ⊢
  have h : y ≤ (y.toNat : ℤ) := by omega
  nlinarith only [ht, h, sq_nonneg (y.toNat : ℤ), Int.natCast_nonneg y.toNat]

/-- First triangular index at which the prefix reaches the target. -/
noncomputable def triangleEnd (y : ℤ) : ℕ := Nat.find (triangle_reaches y)

private theorem other_ge (y : ℤ) : y ≤ others (endpoint y) := by
  unfold endpoint
  exact Nat.find_spec (p := fun b : ℕ => y ≤ others b) _

private theorem other_min {y : ℤ} {b : ℕ} (hy : y ≤ others b) :
    endpoint y ≤ b := by
  unfold endpoint
  exact Nat.find_min' _ hy

private theorem other_step (n : ℕ) :
    others ((n + 1 : ℕ) : ℤ) ≤ others n + (n : ℤ) + 1 := by
  have h := (LargeFactorCut.prime_increment_bounds n).1
  linarith only [h, partition (n : ℤ), partition ((n + 1 : ℕ) : ℤ), total_step n]

private theorem total_mono : Monotone (fun n : ℕ => total (n : ℤ)) :=
  monotone_nat_of_le_succ fun n => by rw [total_step]; omega

private theorem other_mono : Monotone (fun n : ℕ => others (n : ℤ)) := by
  apply monotone_nat_of_le_succ
  intro n
  have h := (LargeFactorCut.prime_increment_bounds n).2
  linarith only [h, partition (n : ℤ), partition ((n+1 : ℕ) : ℤ), total_step n]

private theorem first_excess {f : ℕ → ℤ} {y : ℤ} (at_zero : f 0 < y)
    (reaches : ∃ n, y ≤ f n) (step : ∀ n, f (n+1) ≤ f n + (n : ℤ) + 1) :
    0 ≤ f (Nat.find reaches) - y ∧ f (Nat.find reaches) - y < (Nat.find reaches : ℤ) := by
  have above := Nat.find_spec reaches
  have pos : Nat.find reaches ≠ 0 := fun h => by rw [h] at above; omega
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero pos
  have low : ¬ y ≤ f n := Nat.find_min reaches (by omega)
  rw [hn] at above ⊢
  have hs := step n
  change 0 ≤ f (n+1) - y ∧ f (n+1) - y < ((n+1 : ℕ) : ℤ)
  change y ≤ f (n+1) at above
  push_cast
  omega

/-- The two upper endpoints determine a single residue at the terminal prime. -/
noncomputable def remainderValue (y : ℤ) : ℤ :=
  total (triangleEnd y) + others (endpoint y) - 2*y

/-- Neighboring strict/weak bounds certify the two exact upper endpoints. -/
theorem remainder_at {a b : ℕ} {y : ℤ}
    (at0 : total a < y) (at1 : y ≤ total ((a+1 : ℕ) : ℤ))
    (bt0 : others b < y) (bt1 : y ≤ others ((b+1 : ℕ) : ℤ)) :
    remainderValue y = total ((a+1 : ℕ) : ℤ) + others ((b+1 : ℕ) : ℤ) - 2*y := by
  have lot : y ≤ total (triangleEnd y) := Nat.find_spec (triangle_reaches y)
  have hit : triangleEnd y ≤ a+1 := Nat.find_min' _ at1
  have ah : triangleEnd y = a+1 := by
    by_contra h
    have prior := total_mono (show triangleEnd y ≤ a by omega)
    change total (triangleEnd y) ≤ total (a : ℤ) at prior
    omega
  have bh : endpoint y = b+1 := by
    have lo := other_ge y
    have hi := other_min bt1
    by_contra h
    have prior := other_mono (show endpoint y ≤ b by omega)
    change others (endpoint y) ≤ others (b : ℤ) at prior
    omega
  simp only [remainderValue, ah, bh]

theorem sum_endpoints_of_caps {a b p : ℕ} {y : ℤ}
    (atA : y ≤ total a) (atB : y ≤ others b) (sum : a+b ≤ p) :
    triangleEnd y + endpoint y ≤ p :=
  (Nat.add_le_add (Nat.find_min' (triangle_reaches y) atA) (other_min atB)).trans sum

theorem remainder_bounds {y : ℤ} (hy : 0 < y) :
    0 ≤ remainderValue y ∧
      remainderValue y < (triangleEnd y : ℤ) + (endpoint y : ℤ) := by
  have zeroT : total (0 : ℕ) = 0 := by decide
  have zeroB : others (0 : ℕ) = 0 := by decide
  have ht : 0 ≤ total (triangleEnd y) - y ∧
      total (triangleEnd y) - y < (triangleEnd y : ℤ) := by
    exact first_excess (f := fun n : ℕ => total n) (by omega)
      (triangle_reaches y) (fun n => (total_step n).le)
  have hb : 0 ≤ others (endpoint y) - y ∧
      others (endpoint y) - y < (endpoint y : ℤ) := by
    unfold endpoint
    exact first_excess (f := fun n : ℕ => others n) (by omega) _ other_step
  unfold remainderValue
  omega

theorem exact_iff_hits (y : ℤ) :
    remainderValue y = 0 ↔
      (∃ t : ℕ, total t = y) ∧ (∃ b : ℕ, others b = y) := by
  have lt' : y ≤ total (triangleEnd y) := Nat.find_spec (triangle_reaches y)
  have lb := other_ge y
  unfold remainderValue
  constructor
  · intro hz
    exact ⟨⟨triangleEnd y, by omega⟩, ⟨endpoint y, by omega⟩⟩
  · rintro ⟨⟨t,ht'⟩,⟨b,hb'⟩⟩
    have ta := total_mono (Nat.find_min' (triangle_reaches y) ht'.ge)
    change total (triangleEnd y) ≤ total (t : ℤ) at ta
    have ba := other_mono (other_min hb'.ge)
    change others (endpoint y) ≤ others (b : ℤ) at ba
    omega

theorem dvd_iff_zero_of_span {y : ℤ} {m : ℕ} (hy : 0 < y)
    (span : triangleEnd y + endpoint y ≤ m) :
    (m : ℤ) ∣ remainderValue y ↔ remainderValue y = 0 := by
  constructor
  · intro hd
    have hr := remainder_bounds hy
    by_contra h
    have pos : 0 < remainderValue y := by omega
    have hm := Int.le_of_dvd pos hd
    omega
  · intro hz
    rw [hz]
    exact dvd_zero _

theorem remainder_zero_iff {y : ℤ} {m : ℕ} (hy : 0 < y)
    (span : triangleEnd y + endpoint y ≤ m) :
    (m : ℤ) ∣ remainderValue y ↔
      (∃ t : ℕ, total t = y) ∧ (∃ b : ℕ, others b = y) :=
  (dvd_iff_zero_of_span hy span).trans (exact_iff_hits y)

theorem positive_prefix (p : ℕ) (hp : p.Prime) : (p : ℤ) ≤ primes p := by
  apply Finset.single_le_sum (f := fun z : ℤ => z) _ (Finset.mem_filter.mpr ?_)
  · intro k hk
    have h := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
    omega
  · exact ⟨Finset.mem_Icc.mpr ⟨by exact_mod_cast hp.two_le, le_rfl⟩, by simpa⟩

private theorem square_of_total {n : ℕ} {y : ℤ} (h : total n = y) : squareTest y := by
  refine ⟨2*n+1, ?_⟩
  push_cast
  nlinarith only [twice_total n, h]

/-- The constants allocate enough of p to each of the two ceilings. -/
theorem sum_endpoints_of_bound {floor : ℕ}
    (wheel : ∀ n : ℕ, floor ≤ n → 250 * primes n ≤ 27 * (n : ℤ)^2)
    (p : ℕ) (hp : 2000 < p) (twice : 2*floor ≤ p) :
    triangleEnd (primes p) + endpoint (primes p) ≤ p := by
  let a := 47*p/100
  let b := p-a
  have h1 : 100*a ≤ 47*p := by dsimp [a]; omega
  have h2 : 469*p ≤ 1000*a := by dsimp [a]; omega
  have h3 : 53*p ≤ 100*b := by dsimp [b]; omega
  have high : floor ≤ b := by omega
  have upper := wheel p (by omega)
  have sub := wheel b high
  have sqA' := Nat.mul_self_le_mul_self h2
  have sqB' := Nat.mul_self_le_mul_self h3
  have sqA : (469*(p : ℤ))*(469*p) ≤ (1000*(a : ℤ))*(1000*a) := by exact_mod_cast sqA'
  have sqB : (53*(p : ℤ))*(53*p) ≤ (100*(b : ℤ))*(100*b) := by exact_mod_cast sqB'
  have atA : primes p ≤ total a := by
    nlinarith only [upper, twice_total a, sqA, sq_nonneg (p : ℤ), Int.natCast_nonneg a]
  have atB : primes p ≤ others b := by
    nlinarith only [upper, sub, twice_total b, partition (b : ℤ), sqB,
      sq_nonneg (p : ℤ), Int.natCast_nonneg b]
  have ha : triangleEnd (primes p) ≤ a := Nat.find_min' _ atA
  have hb := other_min atB
  dsimp [b] at hb
  omega

/-- When the two overshoots sum to less than the terminal prime, uniqueness
rules out divisibility at every prime above the known common value. -/
theorem not_dvd_of_unique
    (solved : integerSums ∩ nonprimeSums ∩ primeSums = {28})
    (p : ℕ) (pp : p.Prime) (large : 28 < p)
    (span : triangleEnd (primes p) + endpoint (primes p) ≤ p) :
    ¬ (p : ℤ) ∣ remainderValue (primes p) := by
  intro hd
  have pos : 0 < primes p := by have := positive_prefix p pp; omega
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := (remainder_zero_iff pos span).mp hd
  have hmin := other_mono (other_min hb.ge)
  change others (endpoint (primes p)) ≤ others (b : ℤ) at hmin
  have htot := partition (endpoint (primes p) : ℤ)
  have hs : total (endpoint (primes p)) = primes p + primes (endpoint (primes p)) := by
    have hlo := other_ge (primes p)
    omega
  have small := one_prime_two_squares.mp solved p pp (square_of_total ha) (square_of_total hs)
  have := positive_prefix p pp
  omega

theorem conjecture_of_span
    (bound : ∀ p : ℕ, 1000003 < p → triangleEnd (primes p) + endpoint (primes p) ≤ p) :
    integerSums ∩ nonprimeSums ∩ primeSums = {28} ↔
      ∀ p : ℕ, p.Prime → 1000003 < p → ¬ (p : ℤ) ∣ remainderValue (primes p) := by
  constructor
  · intro solved p pp large
    exact not_dvd_of_unique solved p pp (by omega) (bound p large)
  · intro no
    apply remaining_after_window.mpr
    intro t b p _ large _ pp _ tb tp
    have pos : 0 < primes p := by have := positive_prefix p pp; omega
    exact no p pp large ((remainder_zero_iff pos (bound p large)).mpr
      ⟨⟨t,tp⟩,⟨b,tb.symm.trans tp⟩⟩)

/-- A single divisibility test at the terminal prime is equivalent to
the original uniqueness conjecture above the previously verified range. -/
theorem conjecture_terminal_remainder :
    integerSums ∩ nonprimeSums ∩ primeSums = {28} ↔
      ∀ p : ℕ, p.Prime → 1000003 < p → ¬ (p : ℤ) ∣ remainderValue (primes p) :=
  conjecture_of_span fun p hp =>
    sum_endpoints_of_bound TerminalBound.wheel_bound_1000 p (by omega) (by omega)

end OMA.S_mo_212985.TerminalRemainder

#print axioms OMA.S_mo_212985.TerminalRemainder.conjecture_terminal_remainder
