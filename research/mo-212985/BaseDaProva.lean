import OMAStatements.S_mo_212985

-- Problem: Intersection between the sums of the first positive integers, primes and non primes
-- Upstream: formal-conjectures statements/mo-212985.lean:0 (declaration OMA.S_mo_212985.main)
-- Statement and partial results: @athemiz
-- The unrestricted uniqueness implication remains open.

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
    by_cases hz : f z <;> simp [hz]
    omega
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


private theorem others_step (n : ℕ) :
    others (n+1 : ℕ) = others n + (if (n+1).Prime then 0 else (n+1 : ℕ)) := by
  have segment : Finset.Ioc (n : ℤ) ((n : ℤ)+1) = {(n : ℤ)+1} := by
    ext z
    simp only [Finset.mem_Ioc, Finset.mem_singleton]
    omega
  have step := split_prefix (fun z : ℤ => ¬z.toNat.Prime) 1 (n : ℤ) (n+1)
    (by omega) (by omega)
  rw [segment] at step
  change others ((n : ℤ)+1) = _
  unfold others
  rw [step]
  have zNat : ((n:ℤ)+1).toNat=n+1 := by omega
  by_cases h : (n+1).Prime <;> simp [Finset.filter_singleton,zNat,h]

private def trial (n : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => decide (n % (k+2) ≠ 0) && trial n k

private theorem trial_iff (n k : ℕ) :
    trial n k = true ↔ ∀ m, 2 ≤ m → m ≤ k+1 → ¬ m ∣ n := by
  induction k with
  | zero =>
    simp only [trial, true_iff]
    omega
  | succ k ih =>
    simp only [trial, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro ⟨last, prev⟩ m hm hhi
      rcases eq_or_lt_of_le hhi with eq | lt
      · subst m
        exact fun h => last (Nat.mod_eq_zero_of_dvd h)
      · exact prev m hm (by omega)
    · intro h
      exact ⟨fun hz => h (k+2) (by omega) (by omega) (Nat.dvd_of_mod_eq_zero hz),
        fun m hm hhi => h m hm (by omega)⟩

private def fastPrime (n : ℕ) : Bool :=
  decide (2 ≤ n) && trial n (n.sqrt-1)

private theorem fastPrime_iff (n : ℕ) : fastPrime n=true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt, fastPrime, Bool.and_eq_true, decide_eq_true_eq, trial_iff]
  constructor <;> rintro ⟨h, H⟩ <;> refine ⟨h, fun m hm hhi => H m hm ?_⟩ <;> omega

private def primeEval : ℕ → ℕ
  | 0 => 0
  | n+1 => primeEval n + (if fastPrime (n+1) then n+1 else 0)

private theorem primeEval_eq (n : ℕ) : primes n = (primeEval n : ℤ) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have a := partition (n : ℤ)
    have b := partition ((n+1 : ℕ) : ℤ)
    have c := twice_total n
    have d := twice_total (n+1)
    have e := others_step n
    simp only [primeEval, Nat.cast_add]
    by_cases h : (n+1).Prime
    · simp only [fastPrime_iff, h, if_true, Nat.cast_add, Nat.cast_one, Nat.cast_zero,
        add_zero] at *
      nlinarith only [ih,a,b,c,d,e]
    · simp only [fastPrime_iff, h, if_false, Nat.cast_zero, add_zero, Nat.cast_add,
        Nat.cast_one] at *
      nlinarith only [ih,a,b,c,d,e]


private def allowed (s : ℤ) : Bool :=
  let u := 8*s.toNat+1
  decide ((Nat.sqrt u)^2 ≠ u ∨ s=0 ∨ s=1 ∨ s=28 ∨ s=435 ∨ s=10296 ∨ s=415416)

private def scan : ℕ → ℕ → ℤ → Bool
  | 0, _, s => allowed s
  | fuel+1, b, s => allowed s &&
      scan fuel (b+1) (s + (if fastPrime (b+1) then 0 else (b+1 : ℕ)))

private theorem scan_covers (fuel b n : ℕ) (hlo : b≤n) (hhi : n≤b+fuel)
    (passed : scan fuel b (others b)=true) : allowed (others n)=true := by
  induction fuel generalizing b with
  | zero =>
    have eq : n=b := by omega
    simpa [eq,scan] using passed
  | succ fuel ih =>
    simp only [scan,Bool.and_eq_true] at passed
    rcases eq_or_lt_of_le hlo with eq | lt
    · simpa [eq] using passed.1
    · apply ih (b+1) (by omega) (by omega)
      rw [others_step]
      simpa only [fastPrime_iff] using passed.2

private theorem primes_mono : Monotone primes := by
  intro a b hab
  unfold primes
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro z hz
    obtain ⟨mem,pred⟩ := Finset.mem_filter.mp hz
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp mem
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨lo,hi.trans hab⟩,pred⟩
  · intro z hz _
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hz).1).1
    omega

private theorem prime_gap (n p s : ℤ) (left : primes n<s) (right : s<primes (n+1)) :
    primes p ≠ s := by
  rcases le_or_gt p n with h | h
  · exact ne_of_lt ((primes_mono h).trans_lt left)
  · exact ne_of_gt (right.trans_le (primes_mono (by omega)))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
private theorem finite_scan : scan 1200 0 0=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem small_endpoint (t b p : ℕ) (hb : b≤1200) (hp : p.Prime)
    (same : others b=primes p)
    (square : (2*(t:ℤ)+1)^2=8*primes p+1) : t=7 := by
  have passed : scan 1200 0 (others (0:ℕ))=true := finite_scan
  have check := scan_covers 1200 0 b (by omega) (by omega) passed
  rw [same] at check
  have least : 2 ≤ primes p := by
    have base : primes 2=2 := by decide
    rw [← base]
    exact primes_mono (by exact_mod_cast hp.two_le)
  have hn : 0≤primes p := by omega
  have square' : (2*t+1)^2=8*(primes p).toNat+1 := by
    have tmp : (2*(t:ℤ)+1)^2=8*((primes p).toNat : ℤ)+1 := by
      simpa only [Int.toNat_of_nonneg hn] using square
    exact_mod_cast tmp
  have good : primes p=0 ∨ primes p=1 ∨ primes p=28 ∨ primes p=435 ∨
      primes p=10296 ∨ primes p=415416 := by
    simpa [allowed,←square',Nat.sqrt_eq'] using check
  rcases good with bad | bad | main | bad | bad | bad
  · omega
  · omega
  · have prod : ((t:ℤ)-7)*((t:ℤ)+8)=0 := by nlinarith only [square,main]
    rcases mul_eq_zero.mp prod with h | h <;> omega
  · exact (prime_gap 58 p 435 (by rw [show (58:ℤ) = ((58:ℕ):ℤ) from rfl, primeEval_eq]; decide +kernel) (by rw [show (58:ℤ)+1 = ((59:ℕ):ℤ) from rfl, primeEval_eq]; decide +kernel) bad).elim
  · exact (prime_gap 346 p 10296 (by rw [show (346:ℤ) = ((346:ℕ):ℤ) from rfl, primeEval_eq]; decide +kernel) (by rw [show (346:ℤ)+1 = ((347:ℕ):ℤ) from rfl, primeEval_eq]; decide +kernel) bad).elim
  · exact (prime_gap 2466 p 415416 (by rw [show (2466:ℤ) = ((2466:ℕ):ℤ) from rfl, primeEval_eq]; decide +kernel) (by rw [show (2466:ℤ)+1 = ((2467:ℕ):ℤ) from rfl, primeEval_eq]; decide +kernel) bad).elim

/-- Equivalence with the original conjecture after removing the verified finite base. -/
theorem large_endpoint_criterion :
    integerSums ∩ nonprimeSums ∩ primeSums = {28} ↔
      ∀ t b p : ℕ, 1200 < b → ¬ b.Prime → p.Prime →
        ((b : ℤ)-t)*(b+t+1 : ℤ) = 2*primes b →
        (2*(t : ℤ)+1)^2 = 8*primes p+1 → t=7 := by
  rw [criterion]
  constructor
  · intro H t b p _ hb hp hfactor hsquare
    exact H t b p hb hp hfactor hsquare
  · intro H t b p hb hp hfactor hsquare
    rcases le_or_gt b 1200 with small | large
    · refine small_endpoint t b p small hp ?_ hsquare
      nlinarith only [partition (b:ℤ), twice_total b, hfactor, hsquare]
    · exact H t b p large hb hp hfactor hsquare

private theorem others_mono : Monotone others := by
  intro a b hab
  unfold others
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro z hz
    obtain ⟨mem,pred⟩ := Finset.mem_filter.mp hz
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp mem
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨lo,hi.trans hab⟩,pred⟩
  · intro z hz _
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hz).1).1
    omega

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
/-- The original intersection, restricted by the common value itself. -/
theorem small_value (x : ℤ) (mem : x ∈ integerSums ∩ nonprimeSums ∩ primeSums)
    (limit : x < 615069) : x = 28 := by
  obtain ⟨⟨⟨tz,ht⟩,⟨bz,hb,hC⟩⟩,⟨pz,hp,hP⟩⟩ := mem
  change total tz = x at ht
  change x = others bz at hC
  change x = primes pz at hP
  have tri : total (tz.toNat : ℤ) = x := (normalize tz).1.trans ht
  have other : others (bz.toNat : ℤ) = x := (normalize bz).2.2.trans hC.symm
  have prime : primes (pz.toNat : ℤ) = x := (normalize pz).2.1.trans hP.symm
  have low : others (1202:ℤ) = 615069 := by
    have pc : primes (1202:ℕ) = 107934 := by rw [primeEval_eq]; decide +kernel
    change primes (1202:ℤ) = 107934 at pc
    have twice := twice_total 1202
    change 2*total (1202:ℤ) = (1202:ℤ)*(1202+1) at twice
    have part := partition (1202:ℤ)
    omega
  have bsmall : bz.toNat ≤ 1200 := by
    by_contra! large
    have ex : bz.toNat ≠ 1201 := by
      intro eq
      change ¬ bz.toNat.Prime at hb
      apply hb
      rw [eq]
      decide
    have end_le : (1202:ℤ) ≤ (bz.toNat:ℤ) := by omega
    have bound := others_mono end_le
    omega
  have tsmall := small_endpoint tz.toNat bz.toNat pz.toNat bsmall hp
    (other.trans prime.symm) (by nlinarith only [twice_total tz.toNat, tri, prime])
  rw [tsmall] at tri
  exact tri.symm.trans (by decide)

private theorem gcd_complement {m x y : ℕ} (h : m ∣ x + y) :
    m.gcd x = m.gcd y := by
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left m x)
      ((Nat.dvd_add_iff_right (Nat.gcd_dvd_right m x)).mpr
        (dvd_trans (Nat.gcd_dvd_left m x) h))
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left m y)
      ((Nat.dvd_add_iff_left (Nat.gcd_dvd_right m y)).mpr
        (dvd_trans (Nat.gcd_dvd_left m y) h))

/-- Computing the divisor from either prime prefix recovers the factors on t and t+1. -/
theorem prime_prefix_divisors (t b p : ℕ) (hc : total t = others b)
    (hp : total t = primes p) :
    let m := b.gcd (Nat.primeCounting b)
    m.gcd (2 * primes b).toNat = m.gcd (2 * primes p).toNat ∧
    m.gcd (2 * primes p).toNat = m.gcd t * m.gcd (t+1) := by
  let m := b.gcd (Nat.primeCounting b)
  change m.gcd _ = m.gcd _ ∧ m.gcd _ = _
  have hb : 0 ≤ primes b := by rw [primeEval_eq]; positivity
  have hcast : ((2 * primes b).toNat : ℤ) = 2 * primes b :=
    Int.toNat_of_nonneg (by omega)
  have htri : 2 * primes p = (t : ℤ) * (t+1) := hp ▸ twice_total t
  have hy : (2 * primes p).toNat = t*(t+1) := by
    rw [htri, Int.toNat_mul (by positivity) (by positivity)]
    simp
  have hsum : (2 * primes b).toNat + t*(t+1) = b*(b+1) := by
    exact_mod_cast (show ((2 * primes b).toNat : ℤ) + (t : ℤ)*(t+1) =
      (b : ℤ)*(b+1) by
      rw [hcast]
      linarith only [twice_total t, twice_total b, partition (b : ℤ), hc])
  rw [hy]
  constructor
  · apply gcd_complement
    rw [hsum]
    exact dvd_trans (Nat.gcd_dvd_left b _) (dvd_mul_right b (b+1))
  · exact (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right t)).gcd_mul m

/-- In the primitive case the divisor read from the prime sum must divide t+1. -/
theorem primitive_prefix_divides_succ (t b p : ℕ) (hc : total t = others b)
    (hp : total t = primes p) (hprim : (b.gcd (Nat.primeCounting b)).gcd t = 1) :
    (b.gcd (Nat.primeCounting b)).gcd (2 * primes b).toNat ∣ t+1 := by
  obtain ⟨same, split⟩ := prime_prefix_divisors t b p hc hp
  rw [same, split, hprim, one_mul]
  exact Nat.gcd_dvd_right _ _

private def wheel (n : ℕ) : ℕ :=
  if n%2 ≠ 0 ∧ n%3 ≠ 0 ∧ n%5 ≠ 0 ∧ n%7 ≠ 0 then 1 else 0

private def wheelCount : ℕ → ℕ
  | 0 => 0
  | n+1 => wheelCount n + wheel (n+1)

private theorem wheel_period (n : ℕ) : wheel (n+210) = wheel n := by
  simp [wheel, Nat.add_mod]

set_option maxRecDepth 5000 in
private theorem wheel_block (n : ℕ) : wheelCount (n+210) = wheelCount n + 48 := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    change wheelCount (n+210) + wheel ((n+1)+210) = wheelCount n + wheel (n+1) + 48
    rw [ih, wheel_period]
    omega

private theorem wheel_prime (p : ℕ) (hp : p.Prime) (large : 7 < p) : wheel p = 1 := by
  have nofactor (k : ℕ) (lo : 2 ≤ k) (hi : k ≤ 7) : p % k ≠ 0 := by
    intro divides
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero divides) with h | h <;> omega
  exact if_pos ⟨nofactor 2 (by decide) (by decide), nofactor 3 (by decide) (by decide),
    nofactor 5 (by decide) (by decide), nofactor 7 (by decide) (by decide)⟩

private theorem prime_sum_budget (n k cap : ℕ) (large : 7 ≤ n) (top : n+k ≤ cap) :
    primeEval (n+k) + cap*wheelCount n ≤ primeEval n + cap*wheelCount (n+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have prev := ih (by omega)
    change primeEval (n+k) + (if fastPrime (n+k+1) then n+k+1 else 0) +
      cap*wheelCount n ≤ primeEval n + cap*(wheelCount (n+k) + wheel (n+k+1))
    rw [Nat.mul_add]
    by_cases hp : fastPrime (n+k+1) = true
    · rw [if_pos hp, wheel_prime _ ((fastPrime_iff _).mp hp) (by omega), Nat.mul_one]
      omega
    · rw [if_neg hp]
      omega

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
private theorem prime_anchor : primeEval 1259 = 117792 := by decide +kernel

set_option maxHeartbeats 1000000 in
private theorem prime_sum_below_square (p : ℕ) (large : 1050 ≤ p) :
    8*primeEval p + 1 < p*p := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases base : p < 1260
    · have mon := primes_mono (show (p : ℤ) ≤ (1259 : ℕ) by exact_mod_cast (show p ≤ 1259 by omega))
      rw [primeEval_eq, primeEval_eq, prime_anchor] at mon
      have mono : primeEval p ≤ 117792 := by exact_mod_cast mon
      have sq := Nat.mul_le_mul large large
      omega
    · let n := p-210
      have add : p = n+210 := by dsimp [n]; omega
      have start : 1050 ≤ n := by dsimp [n]; omega
      have older := ih n (by omega) start
      have budget := prime_sum_budget n 210 p (by omega) (by omega)
      rw [wheel_block, Nat.mul_add] at budget
      rw [add] at budget ⊢
      nlinarith only [older,budget,start]

private def primeTriangleOK (n s : ℕ) : Bool :=
  decide (8*s+1 < n*n ∨ (Nat.sqrt (8*s+1))^2 ≠ 8*s+1 ∨
    (n=5 ∧ s=10) ∨ (n=11 ∧ s=28) ∨ fastPrime n=false)

private def scanPrimeTriangles : ℕ → ℕ → ℕ → Bool
  | 0, n, s => primeTriangleOK n s
  | fuel+1, n, s => primeTriangleOK n s &&
      scanPrimeTriangles fuel (n+1) (s + if fastPrime (n+1) then n+1 else 0)

private theorem prime_scan_covers (fuel n p : ℕ) (lo : n ≤ p) (hi : p ≤ n+fuel)
    (ok : scanPrimeTriangles fuel n (primeEval n) = true) :
    primeTriangleOK p (primeEval p) = true := by
  induction fuel generalizing n with
  | zero => simpa [scanPrimeTriangles, show p=n by omega] using ok
  | succ fuel ih =>
    have pass := Bool.and_eq_true_iff.mp ok
    rcases eq_or_lt_of_le lo with eq | lt
    · simpa [eq] using pass.1
    · exact ih (n+1) (by omega) (by omega) pass.2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
private theorem prime_scan_passed : scanPrimeTriangles 1050 0 0 = true := by decide +kernel

/-- All triangular prime prefixes except 10 and 28 have the small root modulo p. -/
theorem prime_triangular_root (t p : ℕ) (pp : p.Prime) (hit : total t = primes p) :
    2*t+1 < p ∨ (p=5 ∧ primes p=10) ∨ (p=11 ∧ primes p=28) := by
  have eqZ : (2*(t:ℤ)+1)^2 = 8*(primeEval p:ℤ)+1 := by
    have twice := twice_total t
    rw [hit, primeEval_eq] at twice
    nlinarith only [twice]
  have sq : (2*t+1)^2 = 8*primeEval p+1 := by exact_mod_cast eqZ
  have fromSquare (h : 8*primeEval p+1 < p*p) : 2*t+1 < p := by
    by_contra! contrary
    have bound := Nat.mul_le_mul contrary contrary
    nlinarith only [sq,h,bound]
  by_cases large : 1050 ≤ p
  · exact Or.inl (fromSquare (prime_sum_below_square p large))
  have checked := prime_scan_covers 1050 0 p (by omega) (by omega) prime_scan_passed
  have primeTest := (fastPrime_iff p).mpr pp
  simp only [primeTriangleOK, decide_eq_true_eq, ← sq, Nat.sqrt_eq', ne_self_iff_false,
    primeTest, Bool.true_eq_false, or_false, false_or] at checked
  rcases checked with bound | ⟨hp,hs⟩ | ⟨hp,hs⟩
  · exact Or.inl (fromSquare (by simpa only [sq] using bound))
  · exact Or.inr (Or.inl ⟨hp, by rw [primeEval_eq, hs]; decide⟩)
  · exact Or.inr (Or.inr ⟨hp, by rw [primeEval_eq, hs]; decide⟩)

/-- A prime factor at least as large as the last summand in the difference
from an earlier triangular number characterizes 28 in the original intersection. -/
theorem large_factor_iff (x : ℤ) (common : x ∈ integerSums ∩ nonprimeSums ∩ primeSums) :
    (∃ t p u q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ total t = x ∧ primes p = x ∧ u < t ∧
      (q : ℤ) ∣ x-total u) ↔ x = 28 := by
  constructor
  · rintro ⟨t,p,u,q,pp,qq,hpq,ht,hp,hu,hd⟩
    rcases prime_triangular_root t p pp (ht.trans hp.symm) with size | small | main
    · have factor : ((t : ℤ)-u)*(t+u+1:ℤ) = 2*(x-total u) := by
        nlinarith only [twice_total t,twice_total u,ht]
      have divides : (q : ℤ) ∣ ((t : ℤ)-u)*(t+u+1:ℤ) := by
        rw [factor]
        exact dvd_mul_of_dvd_right hd 2
      rcases (Nat.prime_iff_prime_int.mp qq).dvd_mul.mp divides with h | h
      · have := Int.le_of_dvd (by omega : 0 < (t:ℤ)-u) h
        omega
      · have := Int.le_of_dvd (by positivity : 0 < (t:ℤ)+u+1) h
        omega
    · exact small_value x common (by omega)
    · exact hp.symm.trans main.2
  · rintro rfl
    exact ⟨7,11,3,11,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩

theorem smaller_triangle_iff (x : ℤ) (common : x ∈ integerSums ∩ nonprimeSums ∩ primeSums) :
    (∃ t p u : ℕ, p.Prime ∧ total t = x ∧ primes p = x ∧ u < t ∧
      (p : ℤ) ∣ x-total u) ↔ x = 28 := by
  constructor
  · rintro ⟨t,p,u,pp,ht,hp,hu,hd⟩
    exact (large_factor_iff x common).mp ⟨t,p,u,p,pp,pp,le_rfl,ht,hp,hu,hd⟩
  · rintro rfl
    exact ⟨7,11,3,by decide,by decide,by decide,by decide,by decide⟩

/-- The conjecture is equivalent to excluding the remaining branch at large b. -/
theorem remaining_prime_case :
    integerSums ∩ nonprimeSums ∩ primeSums = {28} ↔
      ∀ t b p : ℕ, 1200 < b → ¬ b.Prime → p.Prime → 2*t+1 < p →
        total t = others b → total t = primes p → False := by
  have lower (b : ℕ) (large : 1200 < b) : 50 ≤ others b := by
    have mon := others_mono (show (12:ℤ) ≤ (b:ℤ) by omega)
    have val : others 12 = 50 := by decide
    omega
  constructor
  · intro hall t b p large hb hp _ hc hq
    have mem : total t ∈ integerSums ∩ nonprimeSums ∩ primeSums :=
      ⟨⟨⟨(t:ℤ),rfl⟩,⟨(b:ℤ),by simpa using hb,hc⟩⟩,⟨(p:ℤ),by simpa using hp,hq⟩⟩
    rw [hall] at mem
    have equal := Set.mem_singleton_iff.mp mem
    have above := lower b large
    omega
  · intro exclude
    apply large_endpoint_criterion.mpr
    intro t b p large hb hp fac sq
    have hc : total t = others b := by
      nlinarith only [partition (b:ℤ), twice_total b, twice_total t, fac]
    have hq : total t = primes p := by nlinarith only [twice_total t, sq]
    have above := lower b large
    have root := prime_triangular_root t p hp hq
    rcases root with size | ⟨_,small⟩ | ⟨_,small⟩
    · exact (exclude t b p large hb hp size hc hq).elim
    · omega
    · omega

private def smallLcm : ℕ → ℕ
  | 0 => 1
  | n+1 => (smallLcm n).lcm (n+1)

private theorem divides_smallLcm {k : ℕ} (pos : 0 < k) : ∀ n, k ≤ n → k ∣ smallLcm n := by
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    intro h
    rcases eq_or_lt_of_le h with e | lt
    · subst k
      exact Nat.dvd_lcm_right _ _
    · exact (ih (by omega)).trans (Nat.dvd_lcm_left _ _)

private theorem smallLcm_dvd_factorial (n : ℕ) : smallLcm n ∣ n.factorial := by
  induction n with
  | zero => decide
  | succ n ih =>
    apply Nat.lcm_dvd
    · exact ih.trans (Nat.factorial_dvd_factorial (Nat.le_succ n))
    · exact Nat.dvd_factorial (by omega) le_rfl

-- lcm(1,...,1000), expressed once as a numeral for kernel reduction.
private def windowModulus : ℕ := 7128865274665093053166384155714272920668358861885893040452001991154324087581111499476444151913871586911717817019575256512980264067621009251465871004305131072686268143200196609974862745937188343705015434452523739745298963145674982128236956232823794011068809262317708861979540791247754558049326475737829923352751796735248042463638051137034331214781746850878453485678021888075373249921995672056932029099390891687487672697950931603520000

set_option maxRecDepth 50000 in
private theorem windowModulus_eq : windowModulus = smallLcm 1000 := by decide +kernel

private def windowTest (n : ℕ) : Bool :=
  decide (Nat.gcd n windowModulus = 1)

private theorem windowTest_iff (n : ℕ) (lo : 1000 < n) (hi : n ≤ 1000003) :
    windowTest n = true ↔ n.Prime := by
  change decide (n.Coprime windowModulus) = true ↔ _
  rw [decide_eq_true_eq, windowModulus_eq]
  constructor
  · intro h
    by_contra hn
    have sq := Nat.minFac_sq_le_self (by omega : 0 < n) hn
    have bound : n.minFac ≤ 1000 := by
      by_contra! large
      have bad := Nat.pow_le_pow_left (show 1001 ≤ n.minFac by omega) 2
      omega
    have d := Nat.dvd_gcd (Nat.minFac_dvd n) (divides_smallLcm (Nat.minFac_pos n) 1000 bound)
    rw [show n.gcd (smallLcm 1000) = 1 from h] at d
    have := Nat.minFac_prime (show n≠1 by omega)
    have := this.two_le
    have := Nat.le_of_dvd (by decide : 0 < 1) d
    omega
  · intro hp
    exact (hp.coprime_factorial_of_lt lo).of_dvd_right (smallLcm_dvd_factorial 1000)

private def allowedPrefix (s : ℕ) : Bool :=
  decide (s < 615069 ∨ s = 4218060 ∨ (Nat.sqrt (8*s+1))^2 ≠ 8*s+1)

/-- Returns the final prime sum, or zero if an unlisted triangular prefix occurs. -/
private def windowRun : ℕ → ℕ → ℕ → ℕ
  | 0, _, s => s
  | count+1, n, s =>
      if windowTest (n+1) then
        let next := s + (n+1)
        if allowedPrefix next then windowRun count (n+1) next else 0
      else windowRun count (n+1) s

private theorem windowRun_sound (k n v : ℕ) (lo : 1000 ≤ n) (hi : n+k ≤ 1000003)
    (good : allowedPrefix (primeEval n) = true) (pos : 0 < v)
    (run : windowRun k n (primeEval n) = v) :
    primeEval (n+k) = v ∧ ∀ p, n ≤ p → p ≤ n+k → allowedPrefix (primeEval p) = true := by
  induction k generalizing n with
  | zero =>
    exact ⟨run, fun p a b => by simpa [show p=n by omega] using good⟩
  | succ k ih =>
    have test : windowTest (n+1) = fastPrime (n+1) := by
      apply Bool.eq_iff_iff.mpr
      rw [windowTest_iff _ (by omega) (by omega), fastPrime_iff]
    have nextGood : allowedPrefix (primeEval (n+1)) = true ∧
        windowRun k (n+1) (primeEval (n+1)) = v := by
      rw [windowRun, test] at run
      cases hp : fastPrime (n+1) with
      | false => simpa [primeEval, hp] using And.intro good (by simpa [hp] using run :
          windowRun k (n+1) (primeEval n) = v)
      | true =>
        simp only [hp, if_true] at run
        cases valid : allowedPrefix (primeEval n + (n+1)) with
        | false => simp [valid] at run; omega
        | true => simpa [primeEval, hp] using And.intro valid (by simpa [valid] using run :
            windowRun k (n+1) (primeEval n + (n+1)) = v)
    obtain ⟨last, covered⟩ := ih (n+1) (by omega) (by omega) nextGood.1 nextGood.2
    refine ⟨by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using last, ?_⟩
    intro p l h
    rcases eq_or_lt_of_le l with e | e
    · simpa [← e] using good
    · exact covered p (by omega) (by omega)

private def windowPrefix (n v : ℕ) : Prop :=
  primeEval n = v ∧ ∀ p, 1000 ≤ p → p ≤ n → allowedPrefix (primeEval p) = true

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
private theorem firstWindow : windowPrefix 1000 76127 := by
  have start : primeEval 1000 = 76127 := by decide +kernel
  refine ⟨start, fun p lo hi => ?_⟩
  rw [show p=1000 by omega, start]
  decide

private theorem extendWindow {n s : ℕ} (k v : ℕ) (prev : windowPrefix n s)
    (lo : 1000 ≤ n) (hi : n+k ≤ 1000003) (pos : 0 < v) (run : windowRun k n s = v) :
    windowPrefix (n+k) v := by
  rw [← prev.1] at run
  obtain ⟨last, cover⟩ := windowRun_sound k n v lo hi (prev.2 n lo le_rfl) pos run
  refine ⟨last, fun p low top => ?_⟩
  rcases le_total p n with h | h
  · exact prev.2 p low h
  · exact cover p h top

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
private theorem excluded_other_prefix (b : ℤ) : others b ≠ 4218060 := by
  have eval : primes (3114:ℕ) = 633492 := by rw [primeEval_eq]; decide +kernel
  have eval' : primes (3115:ℕ) = 633492 := by rw [primeEval_eq]; decide +kernel
  have below := partition (3114:ℤ)
  have above := partition (3115:ℤ)
  have tri := twice_total 3114
  have tri' := twice_total 3115
  change primes (3114:ℤ) = _ at eval
  change primes (3115:ℤ) = _ at eval'
  change 2 * total (3114:ℤ) = (3114:ℤ)*(3114+1) at tri
  change 2 * total (3115:ℤ) = (3115:ℤ)*(3115+1) at tri'
  rcases le_or_gt b 3114 with h | h
  · have bound := others_mono h
    omega
  · have bound := others_mono (show (3115:ℤ) ≤ b by omega)
    omega

/-- Convert a checked window of prime prefixes into a bound on the official intersection. -/
private theorem uniqueness_from_window {endIndex endSum : ℕ} (cert : windowPrefix endIndex endSum)
    (x : ℤ) (mem : x ∈ integerSums ∩ nonprimeSums ∩ primeSums) (upper : x < endSum) :
    x = 28 := by
  by_cases small : x < 615069
  · exact small_value x mem small
  obtain ⟨⟨⟨t,ht⟩,⟨b,_,hc⟩⟩,⟨p,_,hp⟩⟩ := mem
  change total t = x at ht
  change x = others b at hc
  change x = primes p at hp
  have tri := ((normalize t).1.trans ht)
  have prime := ((normalize p).2.1.trans hp.symm)
  have start : primes (1000:ℕ) = 76127 := by rw [primeEval_eq,firstWindow.1]; rfl
  have finish : primes (endIndex:ℤ) = endSum := by rw [primeEval_eq,cert.1]
  have lo : 1000 ≤ p.toNat := by
    by_contra! h
    have mon := primes_mono (show (p.toNat:ℤ) ≤ (1000:ℕ) by omega)
    omega
  have hi : p.toNat ≤ endIndex := by
    by_contra! h
    have mon := primes_mono (show (endIndex:ℤ) ≤ (p.toNat:ℤ) by omega)
    omega
  have valid := cert.2 p.toNat lo hi
  rw [primeEval_eq] at prime
  have twice := twice_total t.toNat
  have square : (2*t.toNat+1)^2 = 8*primeEval p.toNat+1 := by
    exact_mod_cast (show (2*(t.toNat:ℤ)+1)^2 = 8*(primeEval p.toNat:ℤ)+1 by
      nlinarith only [tri,prime,twice])
  simp only [allowedPrefix, decide_eq_true_eq, ← square, Nat.sqrt_eq', ne_self_iff_false,
    or_false] at valid
  have gap := excluded_other_prefix b
  omega

/-- Check successive endpoints and sums in small blocks, resetting both to
the supplied numerals after each successful check. -/
private def checkWindows (n s : ℕ) (endIndex endSum : ℕ) : List (ℕ × ℕ) → Bool
  | [] => decide (n = endIndex ∧ s = endSum)
  | (b,v) :: rest =>
      decide (n ≤ b ∧ b ≤ 1000003 ∧ 0 < v) &&
      decide (windowRun (b-n) n s = v) && checkWindows b v endIndex endSum rest

private theorem checkWindows_sound {endIndex endSum : ℕ} (rows : List (ℕ × ℕ)) (n s : ℕ)
    (lo : 1000 ≤ n) (prev : windowPrefix n s) (pass : checkWindows n s endIndex endSum rows) :
    windowPrefix endIndex endSum := by
  induction rows generalizing n s with
  | nil =>
    obtain ⟨rfl,rfl⟩ := (by simpa [checkWindows] using pass : n=endIndex ∧ s=endSum)
    exact prev
  | cons entry rest ih =>
    obtain ⟨b,v⟩ := entry
    simp only [checkWindows, Bool.and_eq_true, decide_eq_true_eq] at pass
    obtain ⟨⟨⟨hb,hi,hv⟩,run⟩,remaining⟩ := pass
    have step := extendWindow (b-n) v prev lo (by omega) hv run
    rw [show n+(b-n)=b by omega] at step
    exact ih b v (by omega) step remaining

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_8500 : windowPrefix 8500 4166922 :=
  checkWindows_sound [(1750, 218759), (2500, 420812), (3250, 678006), (4000, 1013507), (4750, 1401644), (5500, 1842160), (6250, 2352313), (7000, 2935471), (7750, 3541793), (8500, 4166922)]
    1000 76127 (by decide) firstWindow (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_16000 : windowPrefix 16000 13969505 :=
  checkWindows_sound [(9250, 4938359), (10000, 5736396), (10750, 6576549), (11500, 7434036), (12250, 8337504), (13000, 9397192), (13750, 10440178), (14500, 11470467), (15250, 12674184), (16000, 13969505)]
    8500 4166922 (by decide) prefix_8500 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_23500 : windowPrefix 23500 28798864 :=
  checkWindows_sound [(16750, 15181275), (17500, 16518955), (18250, 17878689), (19000, 19142429), (19750, 20614615), (20500, 22203528), (21250, 23770087), (22000, 25413565), (22750, 27158337), (23500, 28798864)]
    16000 13969505 (by decide) prefix_16000 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_31000 : windowPrefix 31000 48572993 :=
  checkWindows_sound [(24250, 30828241), (25000, 32405717), (25750, 34258836), (26500, 36218641), (27250, 38152937), (28000, 40170984), (28750, 42300801), (29500, 44426700), (30250, 46428997), (31000, 48572993)]
    23500 28798864 (by decide) prefix_23500 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_38500 : windowPrefix 38500 73479947 :=
  checkWindows_sound [(31750, 50893911), (32500, 53241358), (33250, 55706753), (34000, 58262037), (34750, 60772894), (35500, 63126301), (36250, 65565603), (37000, 68386462), (37750, 71077920), (38500, 73479947)]
    31000 48572993 (by decide) prefix_31000 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_46000 : windowPrefix 46000 103147080 :=
  checkWindows_sound [(39250, 76435687), (40000, 79170666), (40750, 81672834), (41500, 84714566), (42250, 87980662), (43000, 91262257), (43750, 93908260), (44500, 96951555), (45250, 100090857), (46000, 103147080)]
    38500 73479947 (by decide) prefix_38500 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_53500 : windowPrefix 53500 137519095 :=
  checkWindows_sound [(46750, 106347709), (47500, 109410926), (48250, 112808267), (49000, 116163238), (49750, 119816258), (50500, 123324086), (51250, 126631403), (52000, 130502984), (52750, 133960334), (53500, 137519095)]
    46000 103147080 (by decide) prefix_46000 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_61000 : windowPrefix 61000 177172496 :=
  checkWindows_sound [(54250, 141072867), (55000, 145004095), (55750, 148714732), (56500, 152698951), (57250, 157077944), (58000, 160996416), (58750, 165081740), (59500, 169399581), (60250, 173171220), (61000, 177172496)]
    53500 137519095 (by decide) prefix_53500 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_68500 : windowPrefix 68500 220306370 :=
  checkWindows_sound [(61750, 181286313), (62500, 185200322), (63250, 189160689), (64000, 193931124), (64750, 197793522), (65500, 202157047), (66250, 206765915), (67000, 211097430), (67750, 215880229), (68500, 220306370)]
    61000 177172496 (by decide) prefix_61000 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_76000 : windowPrefix 76000 268945061 :=
  checkWindows_sound [(69250, 224852324), (70000, 228890418), (70750, 233885245), (71500, 239291965), (72250, 244180417), (73000, 249119835), (73750, 253743494), (74500, 258636214), (75250, 263727000), (76000, 268945061)]
    68500 220306370 (by decide) prefix_68500 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_83500 : windowPrefix 83500 322239469 :=
  checkWindows_sound [(76750, 273603720), (77500, 278848458), (78250, 284375839), (79000, 289251187), (79750, 294331495), (80500, 299859094), (81250, 305763459), (82000, 311069772), (82750, 316752317), (83500, 322239469)]
    76000 268945061 (by decide) prefix_76000 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_91000 : windowPrefix 91000 378979097 :=
  checkWindows_sound [(84250, 327441433), (85000, 332772280), (85750, 338492203), (86500, 344264384), (87250, 349390079), (88000, 355786074), (88750, 360382292), (89500, 366619848), (90250, 373450582), (91000, 378979097)]
    83500 322239469 (by decide) prefix_83500 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_98500 : windowPrefix 98500 441196340 :=
  checkWindows_sound [(91750, 384643035), (92500, 391184828), (93250, 397685416), (94000, 403770589), (94750, 409905194), (95500, 416659447), (96250, 422890590), (97000, 429171261), (97750, 434915966), (98500, 441196340)]
    91000 378979097 (by decide) prefix_91000 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_106000 : windowPrefix 106000 507334189 :=
  checkWindows_sound [(99250, 447920574), (100000, 454396537), (100750, 460620537), (101500, 467194778), (102250, 474733912), (103000, 480890244), (103750, 486886278), (104500, 493654267), (105250, 500364303), (106000, 507334189)]
    98500 441196340 (by decide) prefix_98500 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_113500 : windowPrefix 113500 578016467 :=
  checkWindows_sound [(106750, 514568909), (107500, 520994043), (108250, 528007948), (109000, 535179150), (109750, 542288091), (110500, 548563656), (111250, 556101524), (112000, 563357919), (112750, 570098725), (113500, 578016467)]
    106000 507334189 (by decide) prefix_106000 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_121000 : windowPrefix 121000 652967586 :=
  checkWindows_sound [(114250, 584964088), (115000, 591841734), (115750, 598994154), (116500, 607236039), (117250, 614483397), (118000, 622600894), (118750, 629585869), (119500, 636493515), (120250, 645003964), (121000, 652967586)]
    113500 578016467 (by decide) prefix_113500 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_128500 : windowPrefix 128500 733173621 :=
  checkWindows_sound [(121750, 661220990), (122500, 669160451), (123250, 676655332), (124000, 685062128), (124750, 692649437), (125500, 700656635), (126250, 709090516), (127000, 716434188), (127750, 724971239), (128500, 733173621)]
    121000 652967586 (by decide) prefix_121000 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_136000 : windowPrefix 136000 816883570 :=
  checkWindows_sound [(129250, 741550980), (130000, 749586246), (130750, 758451602), (131500, 766058118), (132250, 774102235), (133000, 783120857), (133750, 791656797), (134500, 799839420), (135250, 807662938), (136000, 816883570)]
    128500 733173621 (by decide) prefix_128500 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_143500 : windowPrefix 143500 905432672 :=
  checkWindows_sound [(136750, 826703244), (137500, 835617069), (138250, 844028830), (139000, 852761507), (139750, 861404529), (140500, 870233248), (141250, 879530192), (142000, 889019183), (142750, 897418276), (143500, 905432672)]
    136000 816883570 (by decide) prefix_136000 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_151000 : windowPrefix 151000 998809572 :=
  checkWindows_sound [(144250, 914206871), (145000, 923173175), (145750, 932332480), (146500, 941683252), (147250, 950789500), (148000, 960088033), (148750, 969139826), (149500, 979728169), (150250, 989770836), (151000, 998809572)]
    143500 905432672 (by decide) prefix_143500 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_158500 : windowPrefix 158500 1095484469 :=
  checkWindows_sound [(151750, 1009407200), (152500, 1018838566), (153250, 1028009024), (154000, 1037685619), (154750, 1047565139), (155500, 1057027408), (156250, 1066844775), (157000, 1075772350), (157750, 1086471950), (158500, 1095484469)]
    151000 998809572 (by decide) prefix_151000 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_166000 : windowPrefix 166000 1195243372 :=
  checkWindows_sound [(159250, 1105175456), (160000, 1115391666), (160750, 1125656032), (161500, 1135160951), (162250, 1144708564), (163000, 1155767650), (163750, 1165570316), (164500, 1176402754), (165250, 1185141091), (166000, 1195243372)]
    158500 1095484469 (by decide) prefix_158500 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_173500 : windowPrefix 173500 1299815578 :=
  checkWindows_sound [(166750, 1205227036), (167500, 1216758719), (168250, 1225656124), (169000, 1234929769), (169750, 1245599638), (170500, 1257337849), (171250, 1267760102), (172000, 1278400442), (172750, 1290294577), (173500, 1299815578)]
    166000 1195243372 (by decide) prefix_166000 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_181000 : windowPrefix 181000 1410408326 :=
  checkWindows_sound [(174250, 1311116813), (175000, 1321942981), (175750, 1330888016), (176500, 1343745441), (177250, 1355063319), (178000, 1364833386), (178750, 1376070795), (179500, 1388788218), (180250, 1401019034), (181000, 1410408326)]
    173500 1299815578 (by decide) prefix_173500 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_188500 : windowPrefix 188500 1526241207 :=
  checkWindows_sound [(181750, 1420564908), (182500, 1432948376), (183250, 1443918220), (184000, 1455851469), (184750, 1467651465), (185500, 1478759105), (186250, 1492513525), (187000, 1502777028), (187750, 1515328931), (188500, 1526241207)]
    181000 1410408326 (by decide) prefix_181000 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_196000 : windowPrefix 196000 1645049269 :=
  checkWindows_sound [(189250, 1537384532), (190000, 1550847685), (190750, 1560938866), (191500, 1572596319), (192250, 1584875553), (193000, 1597781882), (193750, 1609190731), (194500, 1620446647), (195250, 1632724324), (196000, 1645049269)]
    188500 1526241207 (by decide) prefix_188500 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_203500 : windowPrefix 203500 1766499821 :=
  checkWindows_sound [(196750, 1656439341), (197500, 1668661515), (198250, 1680929153), (199000, 1694237140), (199750, 1705403756), (200500, 1717810714), (201250, 1729061078), (202000, 1742572495), (202750, 1753905571), (203500, 1766499821)]
    196000 1645049269 (by decide) prefix_196000 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_211000 : windowPrefix 211000 1896072084 :=
  checkWindows_sound [(204250, 1777713022), (205000, 1789989610), (205750, 1803132972), (206500, 1816944961), (207250, 1828324068), (208000, 1842233707), (208750, 1856194660), (209500, 1868953411), (210250, 1883645779), (211000, 1896072084)]
    203500 1766499821 (by decide) prefix_203500 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_218500 : windowPrefix 218500 2022759862 :=
  checkWindows_sound [(211750, 1909811659), (212500, 1921265827), (213250, 1933614293), (214000, 1946217954), (214750, 1960151977), (215500, 1972629585), (216250, 1984503140), (217000, 1997068256), (217750, 2011198171), (218500, 2022759862)]
    211000 1896072084 (by decide) prefix_211000 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_226000 : windowPrefix 226000 2161194953 :=
  checkWindows_sound [(219250, 2036984975), (220000, 2052799925), (220750, 2064921234), (221500, 2078851429), (222250, 2092607807), (223000, 2105743282), (223750, 2119590736), (224500, 2133262767), (225250, 2146980810), (226000, 2161194953)]
    218500 2022759862 (by decide) prefix_218500 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_233500 : windowPrefix 233500 2300628864 :=
  checkWindows_sound [(226750, 2174098274), (227500, 2187953721), (228250, 2200712951), (229000, 2216945386), (229750, 2231626666), (230500, 2247504355), (231250, 2259970487), (232000, 2274561184), (232750, 2287574024), (233500, 2300628864)]
    226000 2161194953 (by decide) prefix_226000 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_241000 : windowPrefix 241000 2440624234 :=
  checkWindows_sound [(234250, 2313961445), (235000, 2329212894), (235750, 2341922386), (236500, 2354909173), (237250, 2369121609), (238000, 2381716294), (238750, 2397686333), (239500, 2411316256), (240250, 2426427409), (241000, 2440624234)]
    233500 2300628864 (by decide) prefix_233500 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_248500 : windowPrefix 248500 2592125661 :=
  checkWindows_sound [(241750, 2456313859), (242500, 2471809199), (243250, 2485896037), (244000, 2499782632), (244750, 2516645477), (245500, 2530126846), (246250, 2545862232), (247000, 2561647576), (247750, 2575749643), (248500, 2592125661)]
    241000 2440624234 (by decide) prefix_241000 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_256000 : windowPrefix 256000 2744754536 :=
  checkWindows_sound [(249250, 2607804050), (250000, 2623031151), (250750, 2635048411), (251500, 2652627129), (252250, 2667739085), (253000, 2682644098), (253750, 2696835544), (254500, 2712334931), (255250, 2729160031), (256000, 2744754536)]
    248500 2592125661 (by decide) prefix_248500 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_263500 : windowPrefix 263500 2895937586 :=
  checkWindows_sound [(256750, 2759110820), (257500, 2773768791), (258250, 2788468660), (259000, 2805537376), (259750, 2820322945), (260500, 2834889901), (261250, 2849758912), (262000, 2864408918), (262750, 2881464195), (263500, 2895937586)]
    256000 2744754536 (by decide) prefix_256000 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_271000 : windowPrefix 271000 3061362923 :=
  checkWindows_sound [(264250, 2912560723), (265000, 2928439417), (265750, 2944361925), (266500, 2961127684), (267250, 2976874455), (268000, 2997480878), (268750, 3010094663), (269500, 3028931471), (270250, 3044584857), (271000, 3061362923)]
    263500 2895937586 (by decide) prefix_263500 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_278500 : windowPrefix 278500 3223458837 :=
  checkWindows_sound [(271750, 3076830290), (272500, 3094791002), (273250, 3110345101), (274000, 3124574213), (274750, 3139938033), (275500, 3157820542), (276250, 3175476744), (277000, 3192350697), (277750, 3207883859), (278500, 3223458837)]
    271000 3061362923 (by decide) prefix_271000 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_286000 : windowPrefix 286000 3393936359 :=
  checkWindows_sound [(279250, 3240747527), (280000, 3255847671), (280750, 3273231231), (281500, 3290096771), (282250, 3309544194), (283000, 3325936568), (283750, 3340954721), (284500, 3358570529), (285250, 3377370119), (286000, 3393936359)]
    278500 3223458837 (by decide) prefix_278500 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_293500 : windowPrefix 293500 3561727214 :=
  checkWindows_sound [(286750, 3409688746), (287500, 3425480421), (288250, 3439874679), (289000, 3456904168), (289750, 3475711111), (290500, 3493698941), (291250, 3511441224), (292000, 3528354546), (292750, 3545605521), (293500, 3561727214)]
    286000 3393936359 (by decide) prefix_286000 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_301000 : windowPrefix 301000 3735051761 :=
  checkWindows_sound [(294250, 3577892439), (295000, 3596159343), (295750, 3610630968), (296500, 3628988370), (297250, 3647392226), (298000, 3664357433), (298750, 3681364768), (299500, 3698116542), (300250, 3715509934), (301000, 3735051761)]
    293500 3561727214 (by decide) prefix_293500 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_308500 : windowPrefix 308500 3917574366 :=
  checkWindows_sound [(301750, 3752833064), (302500, 3768541684), (303250, 3787319110), (304000, 3807356100), (304750, 3826530969), (305500, 3847584570), (306250, 3864407927), (307000, 3883725174), (307750, 3902167064), (308500, 3917574366)]
    301000 3735051761 (by decide) prefix_301000 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_316000 : windowPrefix 316000 4102427304 :=
  checkWindows_sound [(309250, 3936106152), (310000, 3954371771), (310750, 3972995273), (311500, 3989484118), (312250, 4007573524), (313000, 4027268175), (313750, 4047012284), (314500, 4066488130), (315250, 4083490446), (316000, 4102427304)]
    308500 3917574366 (by decide) prefix_308500 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_323500 : windowPrefix 323500 4297752867 :=
  checkWindows_sound [(316750, 4121725733), (317500, 4142021021), (318250, 4161729417), (319000, 4181483075), (319750, 4202881344), (320500, 4222728878), (321250, 4241019169), (322000, 4259994410), (322750, 4279658183), (323500, 4297752867)]
    316000 4102427304 (by decide) prefix_316000 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_331000 : windowPrefix 331000 4494095097 :=
  checkWindows_sound [(324250, 4315890427), (325000, 4337316651), (325750, 4357489795), (326500, 4375424272), (327250, 4394381506), (328000, 4416986683), (328750, 4434718003), (329500, 4453806911), (330250, 4475249272), (331000, 4494095097)]
    323500 4297752867 (by decide) prefix_323500 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_338500 : windowPrefix 338500 4694310339 :=
  checkWindows_sound [(331750, 4513977531), (332500, 4534236976), (333250, 4551547326), (334000, 4572230528), (334750, 4591290483), (335500, 4611396839), (336250, 4631214232), (337000, 4652086528), (337750, 4671654524), (338500, 4694310339)]
    331000 4494095097 (by decide) prefix_331000 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_346000 : windowPrefix 346000 4890805953 :=
  checkWindows_sound [(339250, 4711593864), (340000, 4728235705), (340750, 4748316874), (341500, 4769465184), (342250, 4790319913), (343000, 4809505669), (343750, 4830108279), (344500, 4851444249), (345250, 4870412848), (346000, 4890805953)]
    338500 4694310339 (by decide) prefix_338500 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_353500 : windowPrefix 353500 5098896998 :=
  checkWindows_sound [(346750, 4913320756), (347500, 4932065068), (348250, 4953633392), (349000, 4973852974), (349750, 4993766699), (350500, 5014071909), (351250, 5035475108), (352000, 5056922913), (352750, 5078769367), (353500, 5098896998)]
    346000 4890805953 (by decide) prefix_346000 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_361000 : windowPrefix 361000 5303899222 :=
  checkWindows_sound [(354250, 5120129070), (355000, 5143532890), (355750, 5164499323), (356500, 5183016717), (357250, 5201932072), (358000, 5224104906), (358750, 5245609270), (359500, 5268233705), (360250, 5285867208), (361000, 5303899222)]
    353500 5098896998 (by decide) prefix_353500 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_368500 : windowPrefix 368500 5520926961 :=
  checkWindows_sound [(361750, 5324498211), (362500, 5348398863), (363250, 5366544045), (364000, 5390542599), (364750, 5411677535), (365500, 5433586113), (366250, 5455538935), (367000, 5477903188), (367750, 5500312853), (368500, 5520926961)]
    361000 5303899222 (by decide) prefix_361000 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_376000 : windowPrefix 376000 5732817780 :=
  checkWindows_sound [(369250, 5540476728), (370000, 5558589579), (370750, 5579700878), (371500, 5600114795), (372250, 5619081056), (373000, 5642928902), (373750, 5663463349), (374500, 5684788160), (375250, 5710281584), (376000, 5732817780)]
    368500 5520926961 (by decide) prefix_368500 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_383500 : windowPrefix 383500 5949261744 :=
  checkWindows_sound [(376750, 5753895102), (377500, 5775766206), (378250, 5797304421), (379000, 5818886760), (379750, 5842408290), (380500, 5864836181), (381250, 5884642623), (382000, 5906775543), (382750, 5927425143), (383500, 5949261744)]
    376000 5732817780 (by decide) prefix_376000 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_391000 : windowPrefix 391000 6177341653 :=
  checkWindows_sound [(384250, 5973829012), (385000, 5996135414), (385750, 6019642649), (386500, 6043583101), (387250, 6064474155), (388000, 6083855331), (388750, 6105215216), (389500, 6127783128), (390250, 6153514326), (391000, 6177341653)]
    383500 5949261744 (by decide) prefix_383500 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_398500 : windowPrefix 398500 6412187616 :=
  checkWindows_sound [(391750, 6200040445), (392500, 6226313226), (393250, 6251458750), (394000, 6276257443), (394750, 6298343979), (395500, 6321656414), (396250, 6342242474), (397000, 6364056155), (397750, 6386308759), (398500, 6412187616)]
    391000 6177341653 (by decide) prefix_391000 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_406000 : windowPrefix 406000 6638262966 :=
  checkWindows_sound [(399250, 6435323280), (400000, 6458901531), (400750, 6480921904), (401500, 6500978370), (402250, 6522679824), (403000, 6546030770), (403750, 6568619374), (404500, 6593271921), (405250, 6612707685), (406000, 6638262966)]
    398500 6412187616 (by decide) prefix_398500 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_413500 : windowPrefix 413500 6872639242 :=
  checkWindows_sound [(406750, 6660208788), (407500, 6680567006), (408250, 6706670728), (409000, 6730779463), (409750, 6754114072), (410500, 6780361952), (411250, 6803371224), (412000, 6827656909), (412750, 6852396649), (413500, 6872639242)]
    406000 6638262966 (by decide) prefix_406000 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_421000 : windowPrefix 421000 7117967224 :=
  checkWindows_sound [(414250, 6895816708), (415000, 6924011376), (415750, 6948519281), (416500, 6973071988), (417250, 6993916922), (418000, 7019392501), (418750, 7043238226), (419500, 7070480007), (420250, 7092311385), (421000, 7117967224)]
    413500 6872639242 (by decide) prefix_413500 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_428500 : windowPrefix 428500 7360901786 :=
  checkWindows_sound [(421750, 7143672185), (422500, 7165624057), (423250, 7190574662), (424000, 7216414277), (424750, 7241450786), (425500, 7267382851), (426250, 7289102602), (427000, 7312568591), (427750, 7336928244), (428500, 7360901786)]
    421000 7117967224 (by decide) prefix_421000 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_436000 : windowPrefix 436000 7625027643 :=
  checkWindows_sound [(429250, 7384060008), (430000, 7414564289), (430750, 7436084087), (431500, 7464105180), (432250, 7491314117), (433000, 7517702964), (433750, 7545005117), (434500, 7570619804), (435250, 7597147977), (436000, 7625027643)]
    428500 7360901786 (by decide) prefix_428500 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_443500 : windowPrefix 443500 7877960504 :=
  checkWindows_sound [(436750, 7649465747), (437500, 7672196671), (438250, 7694089025), (439000, 7720406945), (439750, 7743256275), (440500, 7769662659), (441250, 7797437000), (442000, 7819959575), (442750, 7846942590), (443500, 7877960504)]
    436000 7625027643 (by decide) prefix_436000 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_451000 : windowPrefix 451000 8135170291 :=
  checkWindows_sound [(444250, 7905036501), (445000, 7933047664), (445750, 7955761665), (446500, 7979852953), (447250, 8002645282), (448000, 8026369583), (448750, 8048786793), (449500, 8076632939), (450250, 8103626361), (451000, 8135170291)]
    443500 7877960504 (by decide) prefix_443500 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_458500 : windowPrefix 458500 8384844080 :=
  checkWindows_sound [(451750, 8159545803), (452500, 8183053753), (453250, 8206603453), (454000, 8230646428), (454750, 8255181878), (455500, 8283856473), (456250, 8309384877), (457000, 8334956121), (457750, 8363312451), (458500, 8384844080)]
    451000 8135170291 (by decide) prefix_451000 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_466000 : windowPrefix 466000 8646961895 :=
  checkWindows_sound [(459250, 8412835053), (460000, 8435814139), (460750, 8460673527), (461500, 8488801764), (462250, 8510509973), (463000, 8537341847), (463750, 8562829002), (464500, 8592068223), (465250, 8623215684), (466000, 8646961895)]
    458500 8384844080 (by decide) prefix_458500 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_473500 : windowPrefix 473500 8921767460 :=
  checkWindows_sound [(466750, 8672611724), (467500, 8696903844), (468250, 8728718406), (469000, 8757774052), (469750, 8782182082), (470500, 8812271114), (471250, 8840522464), (472000, 8869291699), (472750, 8895744311), (473500, 8921767460)]
    466000 8646961895 (by decide) prefix_466000 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_481000 : windowPrefix 481000 9199975447 :=
  checkWindows_sound [(474250, 8950200070), (475000, 8978678066), (475750, 9007201498), (476500, 9037670754), (477250, 9062466746), (478000, 9088259206), (478750, 9117441057), (479500, 9146187825), (480250, 9173061205), (481000, 9199975447)]
    473500 8921767460 (by decide) prefix_473500 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_488500 : windowPrefix 488500 9474834248 :=
  checkWindows_sound [(481750, 9228374502), (482500, 9255854957), (483250, 9285308456), (484000, 9313358850), (484750, 9339029685), (485500, 9360860902), (486250, 9385155832), (487000, 9415326112), (487750, 9444081867), (488500, 9474834248)]
    481000 9199975447 (by decide) prefix_481000 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_496000 : windowPrefix 496000 9763822213 :=
  checkWindows_sound [(489250, 9503188614), (490000, 9532077301), (490750, 9560518683), (491500, 9588513460), (492250, 9614579901), (493000, 9640687730), (493750, 9671768805), (494500, 9699934020), (495250, 9730120121), (496000, 9763822213)]
    488500 9474834248 (by decide) prefix_488500 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_503500 : windowPrefix 503500 10042668131 :=
  checkWindows_sound [(496750, 9788640917), (497500, 9816480293), (498250, 9844856898), (499000, 9873777544), (499750, 9906737844), (500500, 9934746636), (501250, 9966303885), (502000, 9990883864), (502750, 10016504889), (503500, 10042668131)]
    496000 9763822213 (by decide) prefix_496000 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_511000 : windowPrefix 511000 10331259740 :=
  checkWindows_sound [(504250, 10072397152), (505000, 10101161729), (505750, 10134515935), (506500, 10160329138), (507250, 10190233489), (508000, 10217645667), (508750, 10245605476), (509500, 10272588303), (510250, 10306239839), (511000, 10331259740)]
    503500 10042668131 (by decide) prefix_503500 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_518500 : windowPrefix 518500 10631382175 :=
  checkWindows_sound [(511750, 10363475075), (512500, 10386006795), (513250, 10419854845), (514000, 10448616523), (514750, 10479992420), (515500, 10503686250), (516250, 10534639108), (517000, 10568219497), (517750, 10603402053), (518500, 10631382175)]
    511000 10331259740 (by decide) prefix_511000 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_526000 : windowPrefix 526000 10931683580 :=
  checkWindows_sound [(519250, 10660439447), (520000, 10691097204), (520750, 10720238932), (521500, 10750465186), (522250, 10782820976), (523000, 10813656051), (523750, 10840350314), (524500, 10869701034), (525250, 10900145788), (526000, 10931683580)]
    518500 10631382175 (by decide) prefix_518500 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_533500 : windowPrefix 533500 11233098727 :=
  checkWindows_sound [(526750, 10965372770), (527500, 10995418913), (528250, 11023396824), (529000, 11050886014), (529750, 11082647934), (530500, 11111804775), (531250, 11143655333), (532000, 11170768838), (532750, 11202711752), (533500, 11233098727)]
    526000 10931683580 (by decide) prefix_526000 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_541000 : windowPrefix 541000 11531264624 :=
  checkWindows_sound [(534250, 11263531336), (535000, 11290796867), (535750, 11318636779), (536500, 11352414108), (537250, 11387311403), (538000, 11411505028), (538750, 11443268749), (539500, 11473458293), (540250, 11500991498), (541000, 11531264624)]
    533500 11233098727 (by decide) prefix_533500 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_548500 : windowPrefix 548500 11835205552 :=
  checkWindows_sound [(541750, 11562665132), (542500, 11594649717), (543250, 11626137411), (544000, 11659298612), (544750, 11684883421), (545500, 11713773446), (546250, 11745980429), (547000, 11773858058), (547750, 11806154541), (548500, 11835205552)]
    541000 11531264624 (by decide) prefix_541000 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_556000 : windowPrefix 556000 12145505012 :=
  checkWindows_sound [(549250, 11869784405), (550000, 11900563183), (550750, 11932485357), (551500, 11963347087), (552250, 11995906790), (553000, 12024643560), (553750, 12058953336), (554500, 12087767032), (555250, 12119948178), (556000, 12145505012)]
    548500 11835205552 (by decide) prefix_548500 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_563500 : windowPrefix 563500 12466218171 :=
  checkWindows_sound [(556750, 12180001030), (557500, 12212311266), (558250, 12242994065), (559000, 12273718466), (559750, 12306723145), (560500, 12343132088), (561250, 12375101307), (562000, 12399251544), (562750, 12434121234), (563500, 12466218171)]
    556000 12145505012 (by decide) prefix_556000 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_571000 : windowPrefix 571000 12787333885 :=
  checkWindows_sound [(564250, 12494413155), (565000, 12527160053), (565750, 12561648290), (566500, 12589954352), (567250, 12620563646), (568000, 12652919965), (568750, 12683042820), (569500, 12715482491), (570250, 12752524960), (571000, 12787333885)]
    563500 12466218171 (by decide) prefix_563500 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_578500 : windowPrefix 578500 13113797073 :=
  checkWindows_sound [(571750, 12816473434), (572500, 12851944908), (573250, 12884596395), (574000, 12918440248), (574750, 12950606392), (575500, 12979938707), (576250, 13015643243), (577000, 13047933599), (577750, 13080265529), (578500, 13113797073)]
    571000 12787333885 (by decide) prefix_571000 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_586000 : windowPrefix 586000 13446857585 :=
  checkWindows_sound [(579250, 13144475328), (580000, 13180991085), (580750, 13211172115), (581500, 13247201941), (582250, 13281533338), (583000, 13311831642), (583750, 13346250497), (584500, 13375455933), (585250, 13410547815), (586000, 13446857585)]
    578500 13113797073 (by decide) prefix_578500 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_593500 : windowPrefix 593500 13781816031 :=
  checkWindows_sound [(586750, 13479695039), (587500, 13517270127), (588250, 13556657010), (589000, 13587265872), (589750, 13616144373), (590500, 13649190251), (591250, 13678733829), (592000, 13708905822), (592750, 13745634214), (593500, 13781816031)]
    586000 13446857585 (by decide) prefix_586000 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_601000 : windowPrefix 601000 14117465323 :=
  checkWindows_sound [(594250, 13812697347), (595000, 13848374433), (595750, 13884689814), (596500, 13915688172), (597250, 13949111396), (598000, 13984967670), (598750, 14016083696), (599500, 14049035755), (600250, 14082028834), (601000, 14117465323)]
    593500 13781816031 (by decide) prefix_593500 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_608500 : windowPrefix 608500 14460962003 :=
  checkWindows_sound [(601750, 14148734971), (602500, 14187270611), (603250, 14221633872), (604000, 14257250855), (604750, 14288679477), (605500, 14323170304), (606250, 14357704653), (607000, 14389856762), (607750, 14425689273), (608500, 14460962003)]
    601000 14117465323 (by decide) prefix_601000 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_616000 : windowPrefix 616000 14806262567 :=
  checkWindows_sound [(609250, 14496277865), (610000, 14533463864), (610750, 14563985400), (611500, 14598817883), (612250, 14635532315), (613000, 14668001718), (613750, 14705417961), (614500, 14734894943), (615250, 14768710500), (616000, 14806262567)]
    608500 14460962003 (by decide) prefix_608500 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_623500 : windowPrefix 623500 15153881852 :=
  checkWindows_sound [(616750, 14845093528), (617500, 14885206629), (618250, 14916716776), (619000, 14950121072), (619750, 14982947127), (620500, 15018914771), (621250, 15054303826), (622000, 15086628144), (622750, 15122725104), (623500, 15153881852)]
    616000 14806262567 (by decide) prefix_616000 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_631000 : windowPrefix 631000 15493190727 :=
  checkWindows_sound [(624250, 15191938883), (625000, 15228166525), (625750, 15260060210), (626500, 15290113212), (627250, 15326471074), (628000, 15359107026), (628750, 15390524330), (629500, 15423866561), (630250, 15461658589), (631000, 15493190727)]
    623500 15153881852 (by decide) prefix_623500 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_638500 : windowPrefix 638500 15852417547 :=
  checkWindows_sound [(631750, 15530443516), (632500, 15570267499), (633250, 15601910289), (634000, 15637392595), (634750, 15677359034), (635500, 15714197520), (636250, 15749806684), (637000, 15785457400), (637750, 15823064175), (638500, 15852417547)]
    631000 15493190727 (by decide) prefix_631000 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_646000 : windowPrefix 646000 16203788258 :=
  checkWindows_sound [(639250, 15879889594), (640000, 15916347211), (640750, 15952847042), (641500, 15987468158), (642250, 16024698554), (643000, 16054904353), (643750, 16089646955), (644500, 16127007209), (645250, 16166987337), (646000, 16203788258)]
    638500 15852417547 (by decide) prefix_638500 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_653500 : windowPrefix 653500 16564368837 :=
  checkWindows_sound [(646750, 16237398294), (647500, 16276225236), (648250, 16317040883), (649000, 16350120372), (649750, 16389083510), (650500, 16422887278), (651250, 16458035872), (652000, 16492572227), (652750, 16533673946), (653500, 16564368837)]
    646000 16203788258 (by decide) prefix_646000 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_661000 : windowPrefix 661000 16939655732 :=
  checkWindows_sound [(654250, 16608178256), (655000, 16644183143), (655750, 16683505347), (656500, 16715001469), (657250, 16749815508), (658000, 16784668057), (658750, 16822194488), (659500, 16857785818), (660250, 16899357511), (661000, 16939655732)]
    653500 16564368837 (by decide) prefix_653500 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_668500 : windowPrefix 668500 17302570894 :=
  checkWindows_sound [(661750, 16974045674), (662500, 17009800830), (663250, 17046921582), (664000, 17086077145), (664750, 17126605358), (665500, 17163851760), (666250, 17202472160), (667000, 17237137928), (667750, 17273844847), (668500, 17302570894)]
    661000 16939655732 (by decide) prefix_661000 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_676000 : windowPrefix 676000 17684393374 :=
  checkWindows_sound [(669250, 17341363690), (670000, 17380202290), (670750, 17419084300), (671500, 17455996427), (672250, 17496982628), (673000, 17532633033), (673750, 17573708498), (674500, 17606740477), (675250, 17647233821), (676000, 17684393374)]
    668500 17302570894 (by decide) prefix_668500 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_683500 : windowPrefix 683500 18063692964 :=
  checkWindows_sound [(676750, 17719563616), (677500, 17757481656), (678250, 17789342423), (679000, 17832774753), (679750, 17871499450), (680500, 17916386728), (681250, 17952472597), (682000, 17993369495), (682750, 18030900240), (683500, 18063692964)]
    676000 17684393374 (by decide) prefix_676000 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_691000 : windowPrefix 691000 18445759868 :=
  checkWindows_sound [(684250, 18102673589), (685000, 18141012157), (685750, 18182134619), (686500, 18218499486), (687250, 18257652855), (688000, 18298908735), (688750, 18338146650), (689500, 18376048853), (690250, 18412611388), (691000, 18445759868)]
    683500 18063692964 (by decide) prefix_683500 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_698500 : windowPrefix 698500 18840361518 :=
  checkWindows_sound [(691750, 18484477954), (692500, 18528774120), (693250, 18564802724), (694000, 18604339339), (694750, 18644613055), (695500, 18684930885), (696250, 18719722305), (697000, 18761518733), (697750, 18804755993), (698500, 18840361518)]
    691000 18445759868 (by decide) prefix_691000 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_706000 : windowPrefix 706000 19228742961 :=
  checkWindows_sound [(699250, 18874607497), (700000, 18910286312), (700750, 18948805967), (701500, 18988770774), (702250, 19025267324), (703000, 19069530665), (703750, 19107513253), (704500, 19149056798), (705250, 19196283139), (706000, 19228742961)]
    698500 18840361518 (by decide) prefix_698500 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_713500 : windowPrefix 713500 19637552131 :=
  checkWindows_sound [(706750, 19271123917), (707500, 19308599282), (708250, 19355319980), (709000, 19393585310), (709750, 19431893458), (710500, 19472370139), (711250, 19516443429), (712000, 19557719413), (712750, 19595476526), (713500, 19637552131)]
    706000 19228742961 (by decide) prefix_706000 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_721000 : windowPrefix 721000 20021316754 :=
  checkWindows_sound [(714250, 19671818407), (715000, 19708266820), (715750, 19749042959), (716500, 19789860914), (717250, 19828571342), (718000, 19863734303), (718750, 19901090723), (719500, 19937046759), (720250, 19978799419), (721000, 20021316754)]
    713500 19637552131 (by decide) prefix_713500 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_728500 : windowPrefix 728500 20427850529 :=
  checkWindows_sound [(721750, 20066761557), (722500, 20106480494), (723250, 20146963512), (724000, 20191828006), (724750, 20232395038), (725500, 20271551444), (726250, 20310023615), (727000, 20351441486), (727750, 20392901493), (728500, 20427850529)]
    721000 20021316754 (by decide) prefix_721000 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_736000 : windowPrefix 736000 20841569008 :=
  checkWindows_sound [(729250, 20471581701), (730000, 20516088664), (730750, 20548956357), (731500, 20590627814), (732250, 20637467918), (733000, 20674099592), (733750, 20711500153), (734500, 20757015243), (735250, 20800374868), (736000, 20841569008)]
    728500 20427850529 (by decide) prefix_728500 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_743500 : windowPrefix 743500 21245456334 :=
  checkWindows_sound [(736750, 20879122045), (737500, 20919663892), (738250, 20962459058), (739000, 21001606571), (739750, 21047445839), (740500, 21086671358), (741250, 21127419665), (742000, 21165984721), (742750, 21207557845), (743500, 21245456334)]
    736000 20841569008 (by decide) prefix_736000 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_751000 : windowPrefix 751000 21639292789 :=
  checkWindows_sound [(744250, 21280418487), (745000, 21317649579), (745750, 21355664240), (746500, 21396701629), (747250, 21434044665), (748000, 21477407035), (748750, 21517820739), (749500, 21565015504), (750250, 21604011886), (751000, 21639292789)]
    743500 21245456334 (by decide) prefix_743500 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_758500 : windowPrefix 758500 22057359311 :=
  checkWindows_sound [(751750, 21687380205), (752500, 21731002587), (753250, 21770151307), (754000, 21811601392), (754750, 21858370512), (755500, 21902923407), (756250, 21939205123), (757000, 21977035391), (757750, 22015662246), (758500, 22057359311)]
    751000 21639292789 (by decide) prefix_751000 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_766000 : windowPrefix 766000 22496409329 :=
  checkWindows_sound [(759250, 22102132034), (760000, 22146949835), (760750, 22190290784), (761500, 22239004648), (762250, 22278621172), (763000, 22318278170), (763750, 22361026740), (764500, 22405343418), (765250, 22452002821), (766000, 22496409329)]
    758500 22057359311 (by decide) prefix_758500 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_773500 : windowPrefix 773500 22923602498 :=
  checkWindows_sound [(766750, 22540091800), (767500, 22579980606), (768250, 22624516806), (769000, 22667558438), (769750, 22711412711), (770500, 22752228852), (771250, 22798480148), (772000, 22841690786), (772750, 22882626775), (773500, 22923602498)]
    766000 22496409329 (by decide) prefix_766000 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_781000 : windowPrefix 781000 23348757493 :=
  checkWindows_sound [(774250, 22972357873), (775000, 23010315738), (775750, 23049859811), (776500, 23090218553), (777250, 23134502250), (778000, 23175715937), (778750, 23223197172), (779500, 23262151278), (780250, 23306602419), (781000, 23348757493)]
    773500 22923602498 (by decide) prefix_773500 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_788500 : windowPrefix 788500 23790563268 :=
  checkWindows_sound [(781750, 23397202101), (782500, 23444129493), (783250, 23480926160), (784000, 23524807918), (784750, 23571870400), (785500, 23615838822), (786250, 23659061115), (787000, 23699180196), (787750, 23740123388), (788500, 23790563268)]
    781000 23348757493 (by decide) prefix_781000 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_796000 : windowPrefix 796000 24233454553 :=
  checkWindows_sound [(789250, 23833951545), (790000, 23873433069), (790750, 23920065748), (791500, 23964368466), (792250, 24007923383), (793000, 24056272938), (793750, 24096737629), (794500, 24145972695), (795250, 24187306799), (796000, 24233454553)]
    788500 23790563268 (by decide) prefix_788500 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_803500 : windowPrefix 803500 24670892810 :=
  checkWindows_sound [(796750, 24275662910), (797500, 24321095683), (798250, 24369765698), (799000, 24408897269), (799750, 24451265606), (800500, 24497673428), (801250, 24547325002), (802000, 24586603683), (802750, 24628326617), (803500, 24670892810)]
    796000 24233454553 (by decide) prefix_796000 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_811000 : windowPrefix 811000 25118113394 :=
  checkWindows_sound [(804250, 24714302886), (805000, 24760972044), (805750, 24810903514), (806500, 24855239615), (807250, 24894777898), (808000, 24935966535), (808750, 24979620459), (809500, 25024124304), (810250, 25068667087), (811000, 25118113394)]
    803500 24670892810 (by decide) prefix_803500 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_818500 : windowPrefix 818500 25562161077 :=
  checkWindows_sound [(811750, 25161117145), (812500, 25209033386), (813250, 25249677578), (814000, 25291171293), (814750, 25338403203), (815500, 25381604492), (816250, 25428925978), (817000, 25472209331), (817750, 25515528986), (818500, 25562161077)]
    811000 25118113394 (by decide) prefix_811000 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_826000 : windowPrefix 826000 26031701030 :=
  checkWindows_sound [(819250, 25599011786), (820000, 25652285583), (820750, 25699868227), (821500, 25745851783), (822250, 25789413046), (823000, 25842060596), (823750, 25890642097), (824500, 25933496049), (825250, 25982164508), (826000, 26031701030)]
    818500 25562161077 (by decide) prefix_818500 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_833500 : windowPrefix 833500 26492252413 :=
  checkWindows_sound [(826750, 26079631872), (827500, 26120987046), (828250, 26169003938), (829000, 26210437750), (829750, 26252736567), (830500, 26299225237), (831250, 26344091919), (832000, 26395653365), (832750, 26446430802), (833500, 26492252413)]
    826000 26031701030 (by decide) prefix_826000 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_841000 : windowPrefix 841000 26934346427 :=
  checkWindows_sound [(834250, 26532277993), (835000, 26576513476), (835750, 26619118569), (836500, 26666777328), (837250, 26709456799), (838000, 26750499398), (838750, 26797447944), (839500, 26844438498), (840250, 26889792150), (841000, 26934346427)]
    833500 26492252413 (by decide) prefix_833500 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_848500 : windowPrefix 848500 27395555683 :=
  checkWindows_sound [(841750, 26979778563), (842500, 27032835440), (843250, 27074979300), (844000, 27119689361), (844750, 27172040043), (845500, 27217677081), (846250, 27256588913), (847000, 27303154496), (847750, 27353996472), (848500, 27395555683)]
    841000 26934346427 (by decide) prefix_841000 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_856000 : windowPrefix 856000 27857452615 :=
  checkWindows_sound [(849250, 27448186011), (850000, 27489818806), (850750, 27537437166), (851500, 27585101860), (852250, 27631103070), (853000, 27677998569), (853750, 27717254165), (854500, 27768501669), (855250, 27808682050), (856000, 27857452615)]
    848500 27395555683 (by decide) prefix_848500 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_863500 : windowPrefix 863500 28332870286 :=
  checkWindows_sound [(856750, 27907122571), (857500, 27955977560), (858250, 28004018488), (859000, 28048667536), (859750, 28093355044), (860500, 28141521772), (861250, 28194034973), (862000, 28239703776), (862750, 28294894522), (863500, 28332870286)]
    856000 27857452615 (by decide) prefix_856000 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_871000 : windowPrefix 871000 28829806687 :=
  checkWindows_sound [(864250, 28384704600), (865000, 28432258349), (865750, 28483315258), (866500, 28530949639), (867250, 28576894740), (868000, 28628082429), (868750, 28677579408), (869500, 28730595645), (870250, 28780179938), (871000, 28829806687)]
    863500 28332870286 (by decide) prefix_863500 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_878500 : windowPrefix 878500 29296963447 :=
  checkWindows_sound [(871750, 28866404979), (872500, 28920478661), (873250, 28959757212), (874000, 29003436758), (874750, 29053276979), (875500, 29103160000), (876250, 29159215334), (877000, 29204799108), (877750, 29247789161), (878500, 29296963447)]
    871000 28829806687 (by decide) prefix_871000 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_886000 : windowPrefix 886000 29786584482 :=
  checkWindows_sound [(879250, 29348816778), (880000, 29398075552), (880750, 29450897722), (881500, 29503765314), (882250, 29546978483), (883000, 29592875331), (883750, 29644111485), (884500, 29692740284), (885250, 29734331171), (886000, 29786584482)]
    878500 29296963447 (by decide) prefix_878500 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_893500 : windowPrefix 893500 30275956864 :=
  checkWindows_sound [(886750, 29836221086), (887500, 29882351152), (888250, 29932958913), (889000, 29985387992), (889750, 30030745659), (890500, 30073470961), (891250, 30120687578), (892000, 30177752218), (892750, 30224155384), (893500, 30275956864)]
    886000 29786584482 (by decide) prefix_886000 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_901000 : windowPrefix 901000 30755969281 :=
  checkWindows_sound [(894250, 30325123257), (895000, 30369853181), (895750, 30423575785), (896500, 30470173331), (897250, 30515913552), (898000, 30566178870), (898750, 30619181545), (899500, 30662339219), (900250, 30706434590), (901000, 30755969281)]
    893500 30275956864 (by decide) prefix_893500 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_908500 : windowPrefix 908500 31254525042 :=
  checkWindows_sound [(901750, 30806445553), (902500, 30851551815), (903250, 30897597056), (904000, 30941873269), (904750, 30994327989), (905500, 31047728704), (906250, 31094834246), (907000, 31151044154), (907750, 31206394571), (908500, 31254525042)]
    901000 30755969281 (by decide) prefix_901000 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_916000 : windowPrefix 916000 31745236556 :=
  checkWindows_sound [(909250, 31314509358), (910000, 31369995683), (910750, 31413692801), (911500, 31464716055), (912250, 31515780919), (913000, 31565063153), (913750, 31602511094), (914500, 31644562832), (915250, 31699454922), (916000, 31745236556)]
    908500 31254525042 (by decide) prefix_908500 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_923500 : windowPrefix 923500 32252922872 :=
  checkWindows_sound [(916750, 31795635547), (917500, 31845159783), (918250, 31901149198), (919000, 31952591730), (919750, 31998558630), (920500, 32052846385), (921250, 32103496260), (922000, 32150499781), (922750, 32207687287), (923500, 32252922872)]
    916000 31745236556 (by decide) prefix_916000 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_931000 : windowPrefix 931000 32766567542 :=
  checkWindows_sound [(924250, 32308354144), (925000, 32361982266), (925750, 32420279409), (926500, 32469364502), (927250, 32519414396), (928000, 32563012569), (928750, 32612215994), (929500, 32666104444), (930250, 32720036408), (931000, 32766567542)]
    923500 32252922872 (by decide) prefix_923500 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_938500 : windowPrefix 938500 33274149855 :=
  checkWindows_sound [(931750, 32810342365), (932500, 32865337230), (933250, 32915711382), (934000, 32965194113), (934750, 33019387263), (935500, 33072687724), (936250, 33119480400), (937000, 33170994277), (937750, 33218801532), (938500, 33274149855)]
    931000 32766567542 (by decide) prefix_931000 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_946000 : windowPrefix 946000 33783909796 :=
  checkWindows_sound [(939250, 33321094619), (940000, 33369015918), (940750, 33419796106), (941500, 33476263746), (942250, 33532775726), (943000, 33580850089), (943750, 33632733582), (944500, 33685603446), (945250, 33732844902), (946000, 33783909796)]
    938500 33274149855 (by decide) prefix_938500 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_953500 : windowPrefix 953500 34291093960 :=
  checkWindows_sound [(946750, 33832174953), (947500, 33880478366), (948250, 33931663218), (949000, 33978145067), (949750, 34029411931), (950500, 34084519377), (951250, 34139669005), (952000, 34188200602), (952750, 34241533118), (953500, 34291093960)]
    946000 33783909796 (by decide) prefix_946000 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_961000 : windowPrefix 961000 34793643245 :=
  checkWindows_sound [(954250, 34340694954), (955000, 34394153602), (955750, 34444787729), (956500, 34494504603), (957250, 34542350999), (958000, 34588317827), (958750, 34643903865), (959500, 34696657042), (960250, 34745611715), (961000, 34793643245)]
    953500 34291093960 (by decide) prefix_953500 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_968500 : windowPrefix 968500 35330961490 :=
  checkWindows_sound [(961750, 34857093941), (962500, 34909047347), (963250, 34963930888), (964000, 35017894006), (964750, 35069005547), (965500, 35126913083), (966250, 35173275699), (967000, 35227405521), (967750, 35270938404), (968500, 35330961490)]
    961000 34793643245 (by decide) prefix_961000 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_976000 : windowPrefix 976000 35868618295 :=
  checkWindows_sound [(969250, 35379404462), (970000, 35434672613), (970750, 35484160738), (971500, 35549225215), (972250, 35604623210), (973000, 35656170939), (973750, 35702890987), (974500, 35757443021), (975250, 35814959644), (976000, 35868618295)]
    968500 35330961490 (by decide) prefix_968500 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_983500 : windowPrefix 983500 36378115077 :=
  checkWindows_sound [(976750, 35920366516), (977500, 35963360414), (978250, 36018123414), (979000, 36069989933), (979750, 36119935716), (980500, 36166002791), (981250, 36218970689), (982000, 36272959186), (982750, 36322076816), (983500, 36378115077)]
    976000 35868618295 (by decide) prefix_976000 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_991000 : windowPrefix 991000 36903334819 :=
  checkWindows_sound [(984250, 36425340405), (985000, 36479492722), (985750, 36534674308), (986500, 36586938417), (987250, 36649110576), (988000, 36691579385), (988750, 36745939774), (989500, 36793418294), (990250, 36846871074), (991000, 36903334819)]
    983500 36378115077 (by decide) prefix_983500 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_998500 : windowPrefix 998500 37446483245 :=
  checkWindows_sound [(991750, 36959843118), (992500, 37013417140), (993250, 37065047678), (994000, 37113735935), (994750, 37170415134), (995500, 37223156161), (996250, 37277928688), (997000, 37328755875), (997750, 37393583036), (998500, 37446483245)]
    991000 36903334819 (by decide) prefix_991000 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem prefix_1000003 : windowPrefix 1000003 37551402026 :=
  checkWindows_sound [(999250, 37503419304), (1000000, 37550402023), (1000003, 37551402026)]
    998500 37446483245 (by decide) prefix_998500 (by decide +kernel)

/-- The only common value below the verified prime sum at 1000003 is 28. -/
theorem certified_range (x : ℤ) (hx : x ∈ integerSums ∩ nonprimeSums ∩ primeSums)
    (limit : x < 37551402026) : x = 28 :=
  uniqueness_from_window prefix_1000003 x hx limit

/-- The upper endpoint of the window is itself between consecutive triangular numbers. -/
theorem certified_closed_range (x : ℤ) (hx : x ∈ integerSums ∩ nonprimeSums ∩ primeSums)
    (limit : x ≤ 37551402026) : x = 28 := by
  rcases lt_or_eq_of_le limit with lt | eq
  · exact certified_range x hx lt
  · obtain ⟨⟨⟨t,ht⟩,_⟩,_⟩ := hx
    change total t = x at ht
    have tri := (normalize t).1.trans (ht.trans eq)
    have square : (2*t.toNat+1)^2 = 8*37551402026+1 := by
      exact_mod_cast (show (2*(t.toNat:ℤ)+1)^2 = 8*37551402026+1 by
        nlinarith only [twice_total t.toNat, tri])
    have impossible : (Nat.sqrt (8*37551402026+1))^2 ≠ 8*37551402026+1 := by decide +kernel
    rw [← square,Nat.sqrt_eq'] at impossible
    exact (impossible rfl).elim

/-- The full conjecture now reduces to prime endpoints beyond the checked window. -/
theorem remaining_after_window :
    integerSums ∩ nonprimeSums ∩ primeSums = {28} ↔
      ∀ t b p : ℕ, 1200 < b → 1000003 < p → ¬ b.Prime → p.Prime → 2*t+1 < p →
        total t = others b → total t = primes p → False := by
  constructor
  · intro solved t b p hb _ nprime pp root hc hp
    exact remaining_prime_case.mp solved t b p hb nprime pp root hc hp
  · intro exclude
    apply remaining_prime_case.mpr
    intro t b p large hb pp root hc hp
    by_cases high : 1000003 < p
    · exact exclude t b p large high hb pp root hc hp
    have mon := primes_mono (show (p:ℤ) ≤ (1000003:ℕ) by omega)
    have endpoint : primes (1000003:ℕ) = 37551402026 := by
      rw [primeEval_eq, prefix_1000003.1]; rfl
    have mem : total t ∈ integerSums ∩ nonprimeSums ∩ primeSums :=
      ⟨⟨⟨(t:ℤ),rfl⟩,⟨(b:ℤ),by simpa using hb,hc⟩⟩,⟨(p:ℤ),by simpa using pp,hp⟩⟩
    have only := certified_closed_range (total t) mem (by omega)
    have lower := others_mono (show (12:ℤ) ≤ b by omega)
    have value : others 12 = 50 := by decide
    omega

end

end OMA.S_mo_212985.Progress

#print axioms OMA.S_mo_212985.Progress.small_endpoint

#print axioms OMA.S_mo_212985.Progress.large_endpoint_criterion
#print axioms OMA.S_mo_212985.Progress.small_value
#print axioms OMA.S_mo_212985.Progress.prime_prefix_divisors
#print axioms OMA.S_mo_212985.Progress.primitive_prefix_divides_succ
#print axioms OMA.S_mo_212985.Progress.prime_triangular_root
#print axioms OMA.S_mo_212985.Progress.large_factor_iff
#print axioms OMA.S_mo_212985.Progress.smaller_triangle_iff
#print axioms OMA.S_mo_212985.Progress.remaining_prime_case

#print axioms OMA.S_mo_212985.Progress.certified_range

#print axioms OMA.S_mo_212985.Progress.certified_closed_range

#print axioms OMA.S_mo_212985.Progress.remaining_after_window
