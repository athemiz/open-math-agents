import Mathlib

/-!
# A common partial sum of the positive integers, primes, and nonprimes

Source: https://mathoverflow.net/questions/212985
Credit: @athemiz
-/

namespace OMA.S_mo_212985

open scoped BigOperators

/-- Sums of all positive integers through an integer endpoint. -/
def integerSums : Set ℤ :=
  Set.range fun n : ℤ => ∑ k ∈ Finset.Icc 1 n, k

/-- Sums of positive nonprimes, including 1, through a nonprime endpoint. -/
def nonprimeSums : Set ℤ :=
  {s | ∃ n : ℤ, ¬ n.toNat.Prime ∧
    s = ∑ k ∈ (Finset.Icc 1 n).filter (fun k => ¬ k.toNat.Prime), k}

/-- Sums of positive primes through a prime endpoint. -/
def primeSums : Set ℤ :=
  {s | ∃ n : ℤ, n.toNat.Prime ∧
    s = ∑ k ∈ (Finset.Icc 2 n).filter (fun k => k.toNat.Prime), k}

end OMA.S_mo_212985

namespace OMA.S_mo_212985.Progress

open scoped BigOperators

noncomputable section

def total (n : ℤ) : ℤ := ∑ k ∈ Finset.Icc 1 n, k

def primes (n : ℤ) : ℤ :=
  ∑ k ∈ (Finset.Icc 2 n).filter (fun k => k.toNat.Prime), k

def others (n : ℤ) : ℤ :=
  ∑ k ∈ (Finset.Icc 1 n).filter (fun k => ¬ k.toNat.Prime), k

theorem witness : (28 : ℤ) ∈ integerSums ∩ nonprimeSums ∩ primeSums := by
  exact ⟨⟨⟨7, by decide⟩, ⟨9, by decide, by decide⟩⟩, ⟨11, by decide, by decide⟩⟩

theorem partition (n : ℤ) : primes n + others n = total n := by
  have same :
      (Finset.Icc 2 n).filter (fun k => k.toNat.Prime) =
      (Finset.Icc 1 n).filter (fun k => k.toNat.Prime) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h, h'⟩, hp⟩
      exact ⟨⟨by omega, h'⟩, hp⟩
    · rintro ⟨⟨h, h'⟩, hp⟩
      have := hp.two_le
      exact ⟨⟨by omega, h'⟩, hp⟩
  unfold primes others total
  rw [same]
  exact Finset.sum_filter_add_sum_filter_not _ _ _

private theorem split_prefix (f : ℤ → Prop) [DecidablePred f] (a t b : ℤ)
    (ha : a ≤ t+1) (hb : t ≤ b) :
    (∑ z ∈ (Finset.Icc a b).filter f, z) =
      (∑ z ∈ (Finset.Icc a t).filter f, z) + ∑ z ∈ (Finset.Ioc t b).filter f, z := by
  have un : (Finset.Icc a b).filter f =
      (Finset.Icc a t).filter f ∪ (Finset.Ioc t b).filter f := by
    ext z
    by_cases hz : f z <;> simp [hz] <;> omega
  have dis : Disjoint ((Finset.Icc a t).filter f) ((Finset.Ioc t b).filter f) := by
    apply Finset.disjoint_left.mpr
    intro z h₁ h₂
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h₁).1).2
    have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h₂).1).1
    omega
  rw [un,Finset.sum_union dis]

/-- At a common triangular value the two tails exchange the two prefix sums. -/
theorem tail_transfer (t b p : ℤ) (ht : 2 ≤ t) (hb : t ≤ b) (hp : t ≤ p) :
    total t = others b ∧ total t = primes p ↔
    (∑ z ∈ (Finset.Ioc t b).filter (fun z => ¬ z.toNat.Prime), z) = primes t ∧
    (∑ z ∈ (Finset.Ioc t p).filter (fun z => z.toNat.Prime), z) = others t := by
  have hc := split_prefix (fun z => ¬ z.toNat.Prime) 1 t b (by omega) hb
  have hq := split_prefix (fun z => z.toNat.Prime) 2 t p (by omega) hp
  change others b = others t + _ at hc
  change primes p = primes t + _ at hq
  have partitioned := partition t
  omega

/-- Whenever the initial primes have mean at most t/2, their sum requires
strictly fewer than half as many nonprime terms after t. -/
theorem tail_strict_half (t b : ℤ) (ht : 2 ≤ t)
    (c : ℤ) (mean : 2*primes t ≤ t*c)
    (tail : (∑ z ∈ (Finset.Ioc t b).filter (fun z => ¬ z.toNat.Prime), z) = primes t)
    (positive : 0 < ((Finset.Ioc t b).filter (fun z => ¬ z.toNat.Prime)).card) :
    2*(((Finset.Ioc t b).filter (fun z => ¬ z.toNat.Prime)).card : ℤ) < c := by
  let I := (Finset.Ioc t b).filter (fun z => ¬ z.toNat.Prime)
  have budget : ∑ _z ∈ I, (t+1) ≤ ∑ z ∈ I, z :=
    Finset.sum_le_sum fun z hz => by
      have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hz).1).1
      omega
  simp only [Finset.sum_const, nsmul_eq_mul] at budget
  change (∑ z ∈ I, z) = primes t at tail
  rw [tail] at budget
  have size : (0:ℤ) < I.card := by exact_mod_cast positive
  change 2*(I.card : ℤ) < c
  by_contra! bad
  have := mul_le_mul_of_nonneg_left bad (by omega : 0 ≤ t)
  nlinarith only [this,mean,budget,size]

theorem twice_total (n : ℕ) : 2 * total n = (n : ℤ) * (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hins : Finset.Icc (1 : ℤ) ((n : ℤ) + 1) =
        insert ((n : ℤ) + 1) (Finset.Icc 1 (n : ℤ)) := by
      ext z
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have notMem : (n : ℤ) + 1 ∉ Finset.Icc 1 (n : ℤ) := by simp
    have step : total ((n : ℤ) + 1) = (n : ℤ) + 1 + total n := by
      simp only [total, hins, Finset.sum_insert notMem]
    rw [Nat.cast_succ, step]
    linarith only [ih]

private theorem normalize (z : ℤ) :
    total (z.toNat : ℤ) = total z ∧ primes (z.toNat : ℤ) = primes z ∧
    others (z.toNat : ℤ) = others z := by
  by_cases hz : 0 ≤ z
  · simp [Int.toNat_of_nonneg hz]
  · have h0 : z.toNat = 0 := Int.toNat_of_nonpos (by omega)
    have h1 : z < 1 := by omega
    have h2 : z < 2 := by omega
    simp [total, primes, others, h0, Finset.Icc_eq_empty_of_lt h1,
      Finset.Icc_eq_empty_of_lt h2]

/-- The two integer equations are necessary and sufficient for a triple.
    The remaining infinite implication has no known proof here. -/
theorem criterion :
    integerSums ∩ nonprimeSums ∩ primeSums = {28} ↔
      ∀ t b p : ℕ, ¬ b.Prime → p.Prime →
        ((b : ℤ) - t) * (b + t + 1 : ℤ) = 2 * primes b →
        (2 * (t : ℤ) + 1)^2 = 8 * primes p + 1 → t = 7 := by
  constructor
  · intro hall t b p hb hp hfactor hsquare
    have hC : total t = others b := by
      nlinarith only [partition (b : ℤ), twice_total b, twice_total t, hfactor]
    have hP : total t = primes p := by nlinarith only [twice_total t, hsquare]
    have hm : total t ∈ integerSums ∩ nonprimeSums ∩ primeSums :=
      ⟨⟨⟨(t : ℤ), rfl⟩, ⟨(b : ℤ), by simpa using hb, hC⟩⟩,
        ⟨(p : ℤ), by simpa using hp, hP⟩⟩
    rw [hall] at hm
    have he : total t = 28 := Set.mem_singleton_iff.mp hm
    have hz : ((t : ℤ) - 7) * (t + 8 : ℤ) = 0 := by nlinarith only [twice_total t, he]
    rcases mul_eq_zero.mp hz with h | h <;> omega
  · intro H
    apply Set.Subset.antisymm
    · rintro x ⟨⟨⟨tz, rfl⟩, ⟨bz, hb, hC⟩⟩, ⟨pz, hp, hP⟩⟩
      change total tz = others bz at hC
      change total tz = primes pz at hP
      have hnC : total (tz.toNat : ℤ) = others (bz.toNat : ℤ) :=
        (normalize tz).1.trans (hC.trans (normalize bz).2.2.symm)
      have hnP : total (tz.toNat : ℤ) = primes (pz.toNat : ℤ) :=
        (normalize tz).1.trans (hP.trans (normalize pz).2.1.symm)
      have ht := H tz.toNat bz.toNat pz.toNat hb hp
        (by nlinarith only [twice_total tz.toNat, twice_total bz.toNat,
                            partition (bz.toNat : ℤ), hnC])
        (by nlinarith only [twice_total tz.toNat, hnP])
      change total tz = 28
      rw [← (normalize tz).1, ht]
      decide
    · simpa only [Set.singleton_subset_iff] using witness

def triangularIndex (s : ℕ) : ℕ := (Nat.sqrt (8 * s + 1) - 1) / 2

theorem recover_index (t : ℕ) : triangularIndex (total (t : ℤ)).toNat = t := by
  have hnon : 0 ≤ total (t : ℤ) := by
    apply Finset.sum_nonneg
    intro z hz
    have := (Finset.mem_Icc.mp hz).1
    omega
  have hZ : (2 * (t : ℤ) + 1)^2 = 8 * (((total t).toNat : ℕ) : ℤ) + 1 := by
    rw [Int.toNat_of_nonneg hnon]
    nlinarith only [twice_total t]
  have hN : (2 * t + 1)^2 = 8 * (total t).toNat + 1 := by exact_mod_cast hZ
  unfold triangularIndex
  rw [← hN, Nat.sqrt_eq']
  omega

private theorem endpoint_bound (b : ℕ) (hb : ¬ b.Prime) : b ≤ (others b).toNat := by
  by_cases h : b = 0
  · simp [h]
  let s := (Finset.Icc 1 (b : ℤ)).filter (fun z => ¬ z.toNat.Prime)
  have hm : (b : ℤ) ∈ s :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, by simpa using hb⟩
  have hn : ∀ z ∈ s, (0 : ℤ) ≤ z := by
    intro z hz
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hz).1).1
    omega
  have hz : (b : ℤ) ≤ others b := Finset.single_le_sum (f := fun z : ℤ => z) hn hm
  omega

/-- For a given prime endpoint the triangular index is fixed. The only
    remaining search is over a finite set of nonprime endpoints. -/
def CounterexampleAt (p : ℕ) : Prop :=
  let s := primes p
  p.Prime ∧ s ≠ 28 ∧ total (triangularIndex s.toNat : ℤ) = s ∧
    ∃ b : Fin (s.toNat + 1), ¬ b.val.Prime ∧ others (b.val : ℤ) = s

instance (p : ℕ) : Decidable (CounterexampleAt p) := by
  unfold CounterexampleAt
  infer_instance

theorem single_prime_criterion :
    integerSums ∩ nonprimeSums ∩ primeSums = {28} ↔ ∀ p : ℕ, ¬ CounterexampleAt p := by
  constructor
  · intro H p ⟨hp, hne, ht, ⟨b, hb, hc⟩⟩
    have hm : primes (p : ℤ) ∈ integerSums ∩ nonprimeSums ∩ primeSums :=
      ⟨⟨⟨(triangularIndex (primes p).toNat : ℤ), ht⟩,
          ⟨(b.val : ℤ), by simpa using hb, hc.symm⟩⟩,
        ⟨(p : ℤ), by simpa using hp, rfl⟩⟩
    rw [H] at hm
    exact hne (Set.mem_singleton_iff.mp hm)
  · intro H
    apply Set.Subset.antisymm
    · rintro x ⟨⟨⟨tz, rfl⟩, ⟨bz, hb, hc⟩⟩, ⟨pz, hp, hs⟩⟩
      change total tz = others bz at hc
      change total tz = primes pz at hs
      change total tz = 28
      by_contra hne
      have ht : total (tz.toNat : ℤ) = primes (pz.toNat : ℤ) :=
        (normalize tz).1.trans (hs.trans (normalize pz).2.1.symm)
      have hother : others (bz.toNat : ℤ) = primes (pz.toNat : ℤ) :=
        (normalize bz).2.2.trans (hc.symm.trans (hs.trans (normalize pz).2.1.symm))
      have hbound := endpoint_bound bz.toNat hb
      rw [hother] at hbound
      apply H pz.toNat
      refine ⟨hp, ?_, ?_, ⟨⟨bz.toNat, by omega⟩, hb, hother⟩⟩
      · exact fun he => hne (hs.trans ((normalize pz).2.1.symm.trans he))
      · rw [← ht, recover_index]
    · simpa only [Set.singleton_subset_iff] using witness

/-- Enlarging the integer endpoint only adds nonnegative terms. -/
theorem others_monotone : Monotone others := by
  intro m n h
  unfold others
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro z hz
    obtain ⟨mem, pred⟩ := Finset.mem_filter.mp hz
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp mem
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨lo,hi.trans h⟩,pred⟩
  · intro z hz _
    have hpos := (Finset.mem_Icc.mp (Finset.mem_filter.mp hz).1).1
    omega

/-- An externally calculated prime prefix at a composite endpoint supplies
a bracket in the precise intersection occurring in the submitted statement. -/
theorem nonprime_bracket (k : ℕ) (s x : ℤ) (hnp : ¬ (k+1).Prime)
    (hps : primes ((k:ℤ)+1)=s)
    (lo : (k:ℤ)*(k+1)-2*s<2*x) (hi : 2*x<((k:ℤ)+1)*(k+2)-2*s) :
    x ∉ integerSums ∩ nonprimeSums ∩ primeSums := by
  have same : primes ((k:ℤ)+1)=primes k := by
    unfold primes
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext z
    simp only [Finset.mem_filter,Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hz,he⟩,hp⟩
      refine ⟨⟨hz,?_⟩,hp⟩
      by_contra! h
      have eq : z=(k:ℤ)+1 := by omega
      subst z
      exact hnp (by simpa using hp)
    · rintro ⟨⟨hz,he⟩,hp⟩
      exact ⟨⟨hz,by omega⟩,hp⟩
  have tk := twice_total k
  have tn := twice_total (k+1)
  push_cast at tn
  have pk := partition (k:ℤ)
  have pn := partition ((k:ℤ)+1)
  have below : others k < x := by linarith only [tk,pk,same,hps,lo]
  have above : x < others ((k:ℤ)+1) := by linarith only [tn,pn,hps,hi]
  rintro ⟨⟨_,⟨n,_,hn⟩⟩,_⟩
  change x=others n at hn
  rcases le_or_gt n (k:ℤ) with le | gt
  · exact (not_lt_of_ge (others_monotone le)) (hn ▸ below)
  · have bound : (k:ℤ)+1≤n := by omega
    exact (not_lt_of_ge (others_monotone bound)) (hn ▸ above)

theorem largest_smooth_target_excluded
    (prime_sum : primes 9704411263291550339 = 1089662713750436622726605467411051839) :
    (45998136269799515357927363847782400000:ℤ) ∉ integerSums ∩ nonprimeSums ∩ primeSums := by
  refine nonprime_bracket 9704411263291550338 _ _ ?_ prime_sum ?_ ?_
  · intro hp
    have div : 211 ∣ (9704411263291550338+1:ℕ) := ⟨45992470442140049,by decide⟩
    rcases (Nat.dvd_prime hp).mp div with h | h <;> omega
  · norm_num
  · norm_num

/-- Excludes the triangular number at the Mersenne prime 2^61-1, conditional
only on the independently computed prime prefix at the upper bracket. -/
theorem mersenne_61_target_excluded
    (prime_sum : primes 2333938073670646743 = 65177474294892887737686414120955261) :
    (2658455991569831744654692615953842176:ℤ) ∉ integerSums ∩ nonprimeSums ∩ primeSums := by
  refine nonprime_bracket 2333938073670646742 _ _ ?_ prime_sum ?_ ?_
  · intro hp
    have div : 3 ∣ (2333938073670646742+1:ℕ) := ⟨777979357890215581,by decide⟩
    rcases (Nat.dvd_prime hp).mp div with h | h <;> omega
  · norm_num
  · norm_num

end

end OMA.S_mo_212985.Progress
