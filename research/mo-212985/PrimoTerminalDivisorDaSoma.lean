import CotaPonderadaDosPrimos
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

namespace OMA.S_mo_212985.UpperTerminalDivisor

open scoped BigOperators

private def value (p : ℕ) := ∑ q ∈ Nat.primesLE p, q

private theorem room {p : ℕ} (hp : p.Prime) (large : 7 ≤ p) :
    2 * value p < (p-1)*p := by
  have pred : ¬ (p-1).Prime := by
    apply Nat.not_prime_of_dvd_of_lt (m := 2) _ (by decide) (by omega)
    obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
    exact ⟨k,by omega⟩
  let extras : Finset ℕ := {1,4,p-1}
  have separate : Disjoint (Nat.primesLE p) extras := by
    rw [Finset.disjoint_left]
    intro q inPrimes listed
    have prime := Nat.prime_of_mem_primesLE inPrimes
    simp only [extras, Finset.mem_insert, Finset.mem_singleton] at listed
    rcases listed with rfl | rfl | rfl
    · exact Nat.not_prime_one prime
    · exact (by decide : ¬Nat.Prime 4) prime
    · exact pred prime
  have sub : Nat.primesLE p ∪ extras ⊆ Finset.range (p+1) := by
    intro q member
    apply Finset.mem_range.mpr
    rcases Finset.mem_union.mp member with isPrime | listed
    · have := Nat.le_of_mem_primesLE isPrime
      omega
    · simp only [extras, Finset.mem_insert, Finset.mem_singleton] at listed
      omega
  have bound := Finset.sum_le_sum_of_subset (f := fun q : ℕ => q) sub
  rw [Finset.sum_union separate] at bound
  have ex : (∑ q ∈ extras, q) = 1+4+(p-1) := by
    simp [extras, show (1:ℕ) ≠ 4 by decide, show 1≠p-1 by omega, show 4≠p-1 by omega]
    omega
  rw [ex] at bound
  have total := Finset.sum_range_id_mul_two (p+1)
  change value p + _ ≤ _ at bound
  have hpred : p-1+1=p := by omega
  simp only [Nat.add_sub_cancel] at total
  nlinarith [congrArg (fun n => n*p) hpred]

/-- The sole prime dividing its own triangular prime prefix is five. -/
theorem classification {p t : ℕ} (hp : p.Prime)
    (tri : 2*(∑ q ∈ Nat.primesLE p, q)=t*(t+1))
    (divides : p ∣ ∑ q ∈ Nat.primesLE p, q) : p=5 ∧ t=4 := by
  change 2*value p=t*(t+1) at tri
  change p ∣ value p at divides
  by_cases large : 7≤p
  · have gap := room hp large
    have positive : 0<value p := by
      have member := Nat.mem_primesLE.mpr (And.intro le_rfl hp)
      have bound : p≤value p := Finset.single_le_sum (f:=fun n : ℕ => n) (fun _ _ => Nat.zero_le _) member
      omega
    have tpos : 0<t := by
      by_contra! h
      have eq : t=0 := by omega
      rw [eq] at tri
      omega
    have below : t+1<p := by
      by_contra! h
      have := Nat.mul_le_mul (show p-1≤t by omega) h
      omega
    have factors : p ∣ t*(t+1) := tri ▸ dvd_mul_of_dvd_right divides 2
    rcases hp.dvd_mul.mp factors with h | h
    · have := Nat.le_of_dvd tpos h
      omega
    · have := Nat.le_of_dvd (by omega : 0<t+1) h
      omega
  · have small : p=2 ∨ p=3 ∨ p=5 := by
      interval_cases p <;> first | decide | norm_num at hp
    rcases small with rfl | rfl | rfl
    · have val : value 2=2 := by decide
      rw [val] at tri
      rcases le_or_gt t 1 with h | h
      · have := Nat.mul_le_mul h (show t+1≤2 by omega)
        omega
      · have := Nat.mul_le_mul (show 2≤t by omega) (show 3≤t+1 by omega)
        omega
    · have val : value 3=5 := by decide
      rw [val] at divides
      norm_num at divides
    · have val : value 5=10 := by decide
      rw [val] at tri
      refine ⟨rfl, ?_⟩
      rcases lt_trichotomy t 4 with h | h | h
      · have := Nat.mul_le_mul (show t≤3 by omega) (show t+1≤4 by omega)
        omega
      · exact h
      · have := Nat.mul_le_mul (show 5≤t by omega) (show 6≤t+1 by omega)
        omega

example : (∑ q ∈ Nat.primesLE 5, q) = 10 ∧ (5:ℕ) ∣ 10 ∧ 2*10=4*(4+1) := by decide

private theorem ten_missing (b : ℤ) : Progress.others b ≠ 10 := by
  have mono : Monotone Progress.others := by
    intro x y h
    unfold Progress.others
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro z hz
      obtain ⟨bound,keep⟩ := Finset.mem_filter.mp hz
      obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp bound
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨lo,hi.trans h⟩,keep⟩
    · intro z hz _
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hz).1).1
      omega
  rcases le_or_gt b 5 with h | h
  · have le := mono h
    rw [show Progress.others 5=5 by decide] at le
    omega
  · have le := mono (show 6≤b by omega)
    rw [show Progress.others 6=11 by decide] at le
    omega

theorem no_divisor_at_a_triple {p t : ℕ} {b : ℤ} (hp : p.Prime)
    (tri : 2*(∑ q ∈ Nat.primesLE p, q)=t*(t+1))
    (lower : Progress.others b = Progress.primes (p:ℤ)) :
    ¬p ∣ ∑ q ∈ Nat.primesLE p, q := by
  intro divides
  obtain ⟨rfl,_⟩ := classification hp tri divides
  exact ten_missing b (lower.trans (by decide))

#print axioms classification
#print axioms no_divisor_at_a_triple

end OMA.S_mo_212985.UpperTerminalDivisor
