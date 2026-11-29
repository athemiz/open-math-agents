import CotaFinaDaRoda
import Mathlib.NumberTheory.Bertrand

namespace OMA.S_mo_212985.TerminalBound

open Progress

/-- `q` is the largest prime strictly below `p`. -/
def IsPreviousPrime (q p : ℕ) : Prop :=
  q.Prime ∧ q < p ∧ ∀ r : ℕ, r.Prime → r < p → r ≤ q

private theorem prefix_step (n : ℕ) :
    primes ((n+1 : ℕ) : ℤ) = primes (n : ℤ) +
      (if (n+1).Prime then ((n+1 : ℕ) : ℤ) else 0) := by
  by_cases zero : n = 0
  · subst n
    decide
  have interval : Finset.Icc (2 : ℤ) ((n : ℤ)+1) =
      insert ((n : ℤ)+1) (Finset.Icc 2 (n : ℤ)) := by
    ext z
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have fresh : ((n : ℤ)+1) ∉ (Finset.Icc 2 (n : ℤ)).filter (fun z => z.toNat.Prime) := by
    simp
  have cast : ((n : ℤ)+1).toNat = n+1 := by omega
  simp only [Nat.cast_add, Nat.cast_one, Progress.primes, interval, Finset.filter_insert, cast]
  by_cases hp : (n+1).Prime <;> simp [hp, Finset.sum_insert fresh, add_comm]

private def lastAt (q n : ℕ) : Prop :=
  (q = 0 ∨ q.Prime) ∧ q ≤ n ∧ ∀ r : ℕ, r.Prime → r ≤ n → r ≤ q

private def checkPrevious : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | fuel+1, base, last, sum =>
    if (base+1).Prime then
      let nextSum := sum + (base+1)
      (!decide (last ∣ nextSum) || decide (base+1 = 11)) &&
        checkPrevious fuel (base+1) (base+1) nextSum
    else checkPrevious fuel (base+1) last sum

private theorem checkPrevious_sound {p q fuel base last sum : ℕ}
    (hp : p.Prime) (hq : IsPreviousPrime q p)
    (below : base < p) (covered : p ≤ base+fuel)
    (state : lastAt last base) (sumOk : (sum : ℤ) = primes (base : ℤ))
    (dvd : (q : ℤ) ∣ primes (p : ℤ)) (scan : checkPrevious fuel base last sum = true) :
    p = 11 := by
  induction fuel generalizing base last sum with
  | zero => omega
  | succ fuel ih =>
    by_cases nextPrime : (base+1).Prime
    · rw [checkPrevious, if_pos nextPrime, Bool.and_eq_true] at scan
      have sumNext : ((sum+(base+1) : ℕ) : ℤ) = primes ((base+1 : ℕ) : ℤ) := by
        rw [prefix_step, if_pos nextPrime, Nat.cast_add, ← sumOk]
      by_cases current : p = base+1
      · subst p
        have qle : q ≤ last := state.2.2 q hq.1 (by have := hq.2.1; omega)
        have lastPrime : last.Prime := by
          rcases state.1 with hz | hl
          · have := hq.1.two_le
            omega
          · exact hl
        have leq : last ≤ q := hq.2.2 last lastPrime (by have := state.2.1; omega)
        have same : last = q := le_antisymm leq qle
        have divides : last ∣ sum+(base+1) := by
          apply Int.natCast_dvd_natCast.mp
          rw [same, sumNext]
          exact dvd
        simpa [divides] using scan.1
      · exact ih (by omega) (by omega)
          ⟨Or.inr nextPrime, le_rfl, fun _ _ h => h⟩ sumNext scan.2
    · rw [checkPrevious, if_neg nextPrime] at scan
      have nextBelow : base+1 < p := by
        by_contra! nlt
        have he : p = base+1 := by omega
        exact nextPrime (he ▸ hp)
      have lastOk : lastAt last (base+1) := by
        refine ⟨state.1, by have := state.2.1; omega, ?_⟩
        intro r hr order
        by_cases endp : r = base+1
        · exact (nextPrime (endp ▸ hr)).elim
        · exact state.2.2 r hr (by omega)
      have sumNext : (sum : ℤ) = primes ((base+1 : ℕ) : ℤ) := by
        rw [prefix_step, if_neg nextPrime, add_zero, sumOk]
      exact ih nextBelow (by omega) lastOk sumNext scan

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem checked_small : checkPrevious 999 0 0 0 = true := by
  decide +kernel

/-- Below 1000 the divisibility by the preceding prime alone singles out 11. -/
theorem small_previous_prime_dvd_prefix {p q : ℕ} (hp : p.Prime) (hq : IsPreviousPrime q p)
    (small : p < 1000) (dvd : (q : ℤ) ∣ primes (p : ℤ)) : p = 11 := by
  exact checkPrevious_sound hp hq hp.pos (by omega)
    ⟨Or.inl rfl, le_rfl, fun _ pp le => by have := pp.two_le; omega⟩ (by decide) dvd checked_small

private theorem prefix_positive {p : ℕ} (hp : 2 ≤ p) : 0 < primes (p : ℤ) := by
  have mem : (2 : ℤ) ∈ (Finset.Icc (2 : ℤ) (p : ℤ)).filter (fun z => z.toNat.Prime) := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by exact_mod_cast hp⟩, by decide⟩
  have lower : (2 : ℤ) ≤ primes (p : ℤ) := by
    unfold primes
    refine Finset.single_le_sum (f := fun i : ℤ => i) ?_ mem
    intro i hi
    exact le_trans (by decide : (0 : ℤ) ≤ 2) (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).1
  omega

private theorem triangular_index_lt_half {p t : ℕ} (large : 1000 ≤ p)
    (hit : primes (p : ℤ) = total (t : ℤ)) : 2*(t+1) < p := by
  by_contra! order
  have bound := wheel_bound_1000 p large
  rw [hit] at bound
  have min : (1000 : ℤ) ≤ p := by exact_mod_cast large
  have ho : (p : ℤ) ≤ 2*((t : ℤ)+1) := by exact_mod_cast order
  have prod := mul_le_mul (show (p : ℤ)-2 ≤ 2*(t : ℤ) by omega) ho
    (show (0 : ℤ) ≤ p by positivity) (show (0 : ℤ) ≤ 2*(t : ℤ) by positivity)
  have hpos : 0 < (p : ℤ) * (17*(p : ℤ)-250) :=
    mul_pos (by omega) (by omega)
  have small : 125*(t : ℤ)*((t : ℤ)+1) ≤ 27*(p : ℤ)^2 := by
    linarith only [bound, twice_total t]
  nlinarith only [prod, hpos, small]

private theorem large_previous_prime_not_dvd {p q t : ℕ} (hp : p.Prime) (hq : IsPreviousPrime q p)
    (large : 1000 ≤ p) (hit : primes (p : ℤ) = total (t : ℤ)) :
    ¬ (q : ℤ) ∣ primes (p : ℤ) := by
  have idx := triangular_index_lt_half large hit
  obtain ⟨r, rprime, rlo, rhi⟩ := Nat.exists_prime_lt_and_le_two_mul ((p-1)/2) (by omega)
  have qt : t+1 < q := by
    have rq := hq.2.2 r rprime (by omega)
    omega
  have tpos : 0 < t := by
    by_contra! zero
    have ht : t = 0 := by omega
    subst t
    have pos := prefix_positive hp.two_le
    rw [hit] at pos
    exact (by decide : ¬ 0 < total ((0 : ℕ) : ℤ)) pos
  intro hd
  have hprod : (q : ℤ) ∣ (t : ℤ)*((t : ℤ)+1) := by
    rw [← twice_total, ← hit]
    exact dvd_mul_of_dvd_right hd 2
  have hdNat : q ∣ t*(t+1) := by exact_mod_cast hprod
  rcases hq.1.dvd_mul.mp hdNat with dt | ds
  · have := Nat.le_of_dvd tpos dt
    omega
  · have := Nat.le_of_dvd (Nat.succ_pos t) ds
    omega

private theorem previous_of_eleven {q : ℕ} (hq : IsPreviousPrime q 11) : q = 7 := by
  have lo := hq.2.2 7 (by decide) (by decide)
  have hi : q ≤ 10 := by have := hq.2.1; omega
  have prime := hq.1
  interval_cases q <;> first
  | rfl
  | exact ((by decide : ¬ (8 : ℕ).Prime) prime).elim
  | exact ((by decide : ¬ (9 : ℕ).Prime) prime).elim
  | exact ((by decide : ¬ (10 : ℕ).Prime) prime).elim

/-- The preceding prime divides a triangular prime prefix precisely at `p = 11`. -/
theorem previous_prime_dvd_triangular_prefix_iff {p q t : ℕ} (hp : p.Prime)
    (hq : IsPreviousPrime q p) (hit : primes (p : ℤ) = total (t : ℤ)) :
    ((q : ℤ) ∣ primes (p : ℤ)) ↔ p = 11 := by
  constructor
  · intro hd
    by_cases small : p < 1000
    · exact small_previous_prime_dvd_prefix hp hq small hd
    · exact (large_previous_prime_not_dvd hp hq (by omega) hit hd).elim
  · rintro rfl
    have h : q = 7 := previous_of_eleven hq
    subst q
    decide +kernel

/-- Recover the terminal prime, its predecessor, the triangular index and the prefix value. -/
theorem previous_prime_dvd_triangular_prefix_value {p q t : ℕ} (hp : p.Prime)
    (hq : IsPreviousPrime q p) (hit : primes (p : ℤ) = total (t : ℤ))
    (hd : (q : ℤ) ∣ primes (p : ℤ)) :
    p = 11 ∧ q = 7 ∧ t = 7 ∧ primes (p : ℤ) = 28 := by
  have terminal := (previous_prime_dvd_triangular_prefix_iff hp hq hit).mp hd
  subst p
  have y : primes ((11 : ℕ) : ℤ) = 28 := by decide +kernel
  have twice := twice_total t
  rw [← hit, y] at twice
  have cut : ((t : ℤ) - 7) * ((t : ℤ) + 8) = 0 := by nlinarith only [twice]
  have cutZ : (t : ℤ) = 7 := by
    rcases mul_eq_zero.mp cut with first | second <;> omega
  exact ⟨rfl, previous_of_eleven hq, by exact_mod_cast cutZ, y⟩

#print axioms previous_prime_dvd_triangular_prefix_iff
#print axioms small_previous_prime_dvd_prefix
#print axioms previous_prime_dvd_triangular_prefix_value

end OMA.S_mo_212985.TerminalBound
