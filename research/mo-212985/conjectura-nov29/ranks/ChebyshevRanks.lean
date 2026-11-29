import EqualRanks
import RankCountEnvelope

namespace OMA.S_mo_212985.ChebyshevRanks

open EqualRanks
open scoped BigOperators

local instance : DecidablePred positiveNonprime :=
  fun n => inferInstanceAs (Decidable (0 < n ∧ ¬ n.Prime))

private theorem counts_partition (x : ℕ) :
    Nat.count Nat.Prime x + Nat.count positiveNonprime x + (if x=0 then 0 else 1) = x := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [Nat.count_succ, Nat.count_succ]
    by_cases hx : x=0
    · subst x
      decide
    · by_cases hp : x.Prime
      · have hnp : ¬positiveNonprime x := fun h => h.2 hp
        simp [hp, hnp, hx] at ih ⊢
        omega
      · have hnp : positiveNonprime x := ⟨by omega,hp⟩
        simp [hp, hnp, hx] at ih ⊢
        omega

private theorem prime_term (n h : ℕ) :
    (h:ℤ)*n ≤ (Nat.nth Nat.Prime n:ℤ)+h*(4:ℤ)^h := by
  have hc := RankCountEnvelope.prime_count (Nat.nth Nat.Prime n) h
  rw [Nat.count_nth_of_infinite primes_infinite] at hc
  exact_mod_cast hc

private theorem nonprime_term (n h : ℕ) :
    ((h:ℤ)-1)*(Nat.nth positiveNonprime n:ℤ) ≤ (h:ℤ)*n+h*((4:ℤ)^h+1) := by
  let b := Nat.nth positiveNonprime n
  have hpos : 0 < b := (Nat.nth_mem_of_infinite nonprimes_infinite n).1
  have ht := counts_partition b
  rw [if_neg (by omega : b ≠ 0)] at ht
  have hindex : Nat.count positiveNonprime b = n :=
    Nat.count_nth_of_infinite nonprimes_infinite n
  rw [hindex] at ht
  have hc := RankCountEnvelope.prime_count b h
  zify at hc ht
  change ((h:ℤ)-1)*(b:ℤ) ≤ _
  nlinarith only [hc, congrArg (fun z : ℤ => (h:ℤ)*z) ht]

theorem prime_sum_lower (i h : ℕ) :
    (h:ℤ)*i*(i-1) ≤ 2*primeRankSum i+2*h*(4:ℤ)^h*i := by
  induction i with
  | zero => simp [primeRankSum]
  | succ i ih =>
    have hs : primeRankSum (i+1)=primeRankSum i+(Nat.nth Nat.Prime i:ℤ) :=
      Finset.sum_range_succ _ _
    rw [hs, Nat.cast_succ]
    nlinarith only [ih, prime_term i h]

theorem nonprime_sum_upper (j h : ℕ) :
    2*((h:ℤ)-1)*nonprimeRankSum j ≤ (h:ℤ)*j*(j-1)+2*h*((4:ℤ)^h+1)*j := by
  induction j with
  | zero => simp [nonprimeRankSum]
  | succ j ih =>
    have hs : nonprimeRankSum (j+1)=nonprimeRankSum j+(Nat.nth positiveNonprime j:ℤ) :=
      Finset.sum_range_succ _ _
    rw [hs,Nat.cast_succ]
    nlinarith only [ih,nonprime_term j h]

/-- Every common prime/nonprime prefix satisfies the whole family of inequalities. -/
theorem envelope {i j : ℕ} (he : primeRankSum i = nonprimeRankSum j) (h : ℕ) (hh : 0<h) :
    ((h:ℤ)-1)*(i:ℤ)^2-(j:ℤ)^2 ≤
      (2*(4:ℤ)^h+1)*(((h:ℤ)-1)*i+j) := by
  have hh' : (0:ℤ)<h := by exact_mod_cast hh
  have a := mul_le_mul_of_nonneg_left (prime_sum_lower i h) (show 0 ≤ (h:ℤ)-1 by omega)
  rw [he] at a
  apply (mul_le_mul_iff_right₀ hh').mp
  nlinarith only [a,nonprime_sum_upper j h]

/-- An explicit finite reduction for any integral bound on the ratio j/i. -/
theorem rank_bound {i j r : ℕ} (hi : 0 < i) (hji : j ≤ r * i)
    (he : primeRankSum i = nonprimeRankSum j) :
    i ≤ (2*4^(r^2+2)+1)*(r^2+1+r) := by
  have e := envelope he (r^2+2) (by omega)
  push_cast at e
  have ji : (j : ℤ) ≤ (r : ℤ)*i := by exact_mod_cast hji
  have js := mul_self_le_mul_self (show (0:ℤ)≤j by positivity) ji
  have fac : 0≤2*(4:ℤ)^(r^2+2)+1 := by positivity
  have front := mul_le_mul_of_nonneg_left ji fac
  have hi' : (0 : ℤ) < i := by exact_mod_cast hi
  have claim : (i:ℤ) ≤ (2*(4:ℤ)^(r^2+2)+1)*((r:ℤ)^2+1+r) := by
    apply (mul_le_mul_iff_left₀ hi').mp
    nlinarith only [e,js,front]
  exact_mod_cast claim

theorem nonprime_sum_simple (j : ℕ) : nonprimeRankSum j ≤ (j:ℤ)*(j+1) := by
  induction j with
  | zero => simp [nonprimeRankSum]
  | succ j ih =>
    have hs : nonprimeRankSum (j+1)=nonprimeRankSum j+(Nat.nth positiveNonprime j:ℤ) :=
      Finset.sum_range_succ _ _
    rw [hs,Nat.cast_succ]
    have hb : (Nat.nth positiveNonprime j:ℤ) ≤ 2*((j:ℤ)+1) := by
      exact_mod_cast nth_nonprime_bound j
    nlinarith only [ih,hb]

#print axioms envelope
#print axioms rank_bound
#print axioms nonprime_sum_simple

end OMA.S_mo_212985.ChebyshevRanks
