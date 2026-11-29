import FourRanksCount
import ChebyshevRanks

namespace OMA.S_mo_212985.HeightBound

open EqualRanks ChebyshevRanks

local instance : DecidablePred positiveNonprime :=
  fun n => inferInstanceAs (Decidable (0 < n ∧ ¬ n.Prime))

def exponent (s : ℕ) := (1602*s+999)/1000
def slack (s : ℕ) := 2^(exponent s) + 7215

theorem count_envelope (s x : ℕ) (hs : 2 ≤ s) :
    s * Nat.count Nat.Prime x ≤ x + s * slack s := by
  let m := exponent s
  have hm : 0 < m := by dsimp [m,exponent]; omega
  have coeff : 1602*s ≤ 1000*m := by dsimp [m,exponent]; omega
  have sx := Nat.mul_le_mul_right x coeff
  have allowance := Nat.mul_le_mul_right (7214000*s) (Nat.succ_le_of_lt hm)
  have cut : Nat.primeCounting (2^m) ≤ 2^m+1 := Nat.count_le Nat.Prime
  have low : Nat.count Nat.Prime x ≤ Nat.primeCounting x :=
    Nat.count_monotone Nat.Prime (Nat.le_succ x)
  have raw := FourRanks.prime_count_step x m
  have mid := (Nat.mul_le_mul_left (1000*m) low).trans raw
  have high := Nat.mul_le_mul_left (1000*m) cut
  have sum := Nat.mul_le_mul_left s (mid.trans (Nat.add_le_add_left high _))
  have finish : (1000*m)*(s*Nat.count Nat.Prime x) ≤ (1000*m)*(x+s*(2^m+7215)) := by
    nlinarith only [sum,sx,allowance]
  exact Nat.le_of_mul_le_mul_left finish (by positivity)

private theorem partition_counts (x : ℕ) :
    Nat.count Nat.Prime x + Nat.count positiveNonprime x + (if x=0 then 0 else 1)=x := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [Nat.count_succ,Nat.count_succ]
    by_cases hx : x=0
    · subst x; decide
    · by_cases hp : x.Prime
      · have hn : ¬ positiveNonprime x := fun h => h.2 hp
        simp [hp,hn,hx] at ih ⊢; omega
      · have hn : positiveNonprime x := ⟨by omega,hp⟩
        simp [hp,hn,hx] at ih ⊢; omega

private theorem term_bounds (s n : ℕ) (hs : 2 ≤ s) :
    (s : ℤ)*n ≤ (Nat.nth Nat.Prime n : ℤ)+s*slack s ∧
    ((s : ℤ)-1)*(Nat.nth positiveNonprime n : ℤ) ≤ s*((n : ℤ)+slack s+1) := by
  constructor
  · have c := count_envelope s (Nat.nth Nat.Prime n) hs
    rw [Nat.count_nth_of_infinite primes_infinite] at c
    exact_mod_cast c
  · let b := Nat.nth positiveNonprime n
    have pos : 0 < b := (Nat.nth_mem_of_infinite nonprimes_infinite n).1
    have part := partition_counts b
    rw [if_neg (by omega : ¬ b=0), Nat.count_nth_of_infinite nonprimes_infinite] at part
    have cz : (s : ℤ)*(Nat.count Nat.Prime b : ℤ) ≤ b+s*slack s := by
      exact_mod_cast count_envelope s b hs
    have pz : (Nat.count Nat.Prime b : ℤ)+n+1=b := by exact_mod_cast part
    change ((s : ℤ)-1)*(b : ℤ) ≤ _
    nlinarith only [cz,congrArg (fun z : ℤ => (s : ℤ)*z) pz]

private theorem sum_bounds (s n : ℕ) (hs : 2 ≤ s) :
    (s : ℤ)*n*((n : ℤ)-1) ≤ 2*primeRankSum n + 2*s*slack s*n ∧
    2*((s : ℤ)-1)*nonprimeRankSum n ≤ s*n*((n : ℤ)-1)+2*s*((slack s : ℤ)+1)*n := by
  induction n with
  | zero => simp [primeRankSum,nonprimeRankSum]
  | succ n ih =>
    rw [show primeRankSum (n+1) = primeRankSum n + (Nat.nth Nat.Prime n : ℤ) from
      Finset.sum_range_succ _ _, show nonprimeRankSum (n+1) =
      nonprimeRankSum n + (Nat.nth positiveNonprime n : ℤ) from Finset.sum_range_succ _ _]
    push_cast
    obtain ⟨a,b⟩ := term_bounds s n hs
    constructor
    · nlinarith only [ih.1,a]
    · nlinarith only [ih.2,b]

def rankCap (r : ℕ) : ℕ := (2*slack (r^2+2)+1)*(r^2+1+r)

/-- Every pair whose nonprime rank is at most r times its prime rank occurs
at a computably bounded prime rank, uniformly in the whole-number ratio r. -/
theorem bounded_prime_rank {i j r : ℕ} (pos : 0 < i) (ratio : j ≤ r*i)
    (meet : primeRankSum i=nonprimeRankSum j) : i ≤ rankCap r := by
  let s := r^2+2
  have hs : 2 ≤ s := by dsimp [s]; omega
  have st : (s : ℤ)=(r : ℤ)^2+2 := by simp [s]
  have lo := (sum_bounds s i hs).1
  have up := (sum_bounds s j hs).2
  rw [meet] at lo
  have hs' : (0 : ℤ) ≤ (s : ℤ)-1 := by omega
  have slo := mul_le_mul_of_nonneg_left lo hs'
  have quadratic : ((s : ℤ)-1)*(i : ℤ)^2-(j : ℤ)^2 ≤ 
      (2*(slack s : ℤ)+1)*(((s : ℤ)-1)*i+j) := by
    apply (mul_le_mul_iff_right₀ (show (0 : ℤ) < s by omega)).mp
    nlinarith only [slo,up]
  have ji : (j : ℤ) ≤ (r : ℤ)*i := by exact_mod_cast ratio
  have sq := mul_self_le_mul_self (show (0 : ℤ) ≤ j by positivity) ji
  have lin := mul_le_mul_of_nonneg_left ji (show 0 ≤ 2*(slack s : ℤ)+1 by positivity)
  have cap : (i : ℤ) ≤ (2*(slack s : ℤ)+1)*((r : ℤ)^2+1+r) := by
    apply (mul_le_mul_iff_left₀ (show (0 : ℤ) < i by exact_mod_cast pos)).mp
    rw [st] at quadratic
    nlinarith only [quadratic,sq,lin]
  exact_mod_cast cap

/-- This explicit mass bound applies to the filtered sums in the original
problem for any whole-number ceiling on their rank ratio. -/
theorem genuine_mass_bound {r : ℕ} {y p b : ℤ} (hp : p.toNat.Prime) (hb : ¬ b.toNat.Prime)
    (ratio : (nonprimeTerms b).card ≤ r*(primeTerms p).card)
    (py : y = ∑ z ∈ primeTerms p,z) (by' : y = ∑ z ∈ nonprimeTerms b,z) :
    y ≤ ((r*rankCap r : ℕ) : ℤ)*((r*rankCap r : ℕ) + 1 : ℤ) := by
  obtain ⟨i,hi,ci,pi⟩ := primeTerms_rank p hp
  by_cases bp : 0 < b
  · obtain ⟨j,_,cj,bj⟩ := nonprimeTerms_rank b hb bp
    rw [ci,cj] at ratio
    have eq : primeRankSum i=nonprimeRankSum j := by rw [← pi,← bj,← py,← by']
    have bound := ratio.trans (Nat.mul_le_mul_left r (bounded_prime_rank hi ratio eq))
    have jle : (j : ℤ) ≤ ((r*rankCap r : ℕ) : ℤ) := by exact_mod_cast bound
    rw [by',bj]
    exact (nonprime_sum_simple j).trans (mul_le_mul jle (by omega) (by positivity) (by positivity))
  · have empty : nonprimeTerms b = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro z hm
      have := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
      omega
    rw [by',empty,Finset.sum_empty]; positivity

#print axioms count_envelope
#print axioms bounded_prime_rank
#print axioms genuine_mass_bound

end OMA.S_mo_212985.HeightBound
