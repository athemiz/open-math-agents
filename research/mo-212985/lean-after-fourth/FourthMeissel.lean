import SomaCrivoLegendre
import PotenciasPrimasNaJanela
import Mathlib.Data.Nat.Sqrt

namespace OMA.S_mo_212985.FourthMeissel

open LegendreSieve Progress
open scoped BigOperators

def primePrefix (v : ℕ) : ℕ := ∑ p ∈ v.primesLE, p

theorem cast_primePrefix (v : ℕ) : (primePrefix v : ℤ) = primes (v : ℤ) := by
  rw [TerminalPrimePower.primes_eq_sum_primesLE]
  simp [primePrefix]

private def roughComposites (v r : ℕ) : Finset ℕ :=
  (Finset.Icc 2 v).filter fun n => ¬n.Prime ∧ r < n.minFac

private def pairs (v r : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  ((v.sqrt).primesLE.filter fun p => r < p).sigma fun p =>
    ((v / p).primesLE).filter fun q => p ≤ q

private def pairValue : (Σ _ : ℕ, ℕ) → ℕ := fun x => x.1 * x.2

private theorem mem_pairs {v r p q : ℕ} :
    (⟨p, q⟩ : Σ _ : ℕ, ℕ) ∈ pairs v r ↔
      (p ≤ v.sqrt ∧ p.Prime ∧ r < p) ∧ (q ≤ v / p ∧ q.Prime ∧ p ≤ q) := by
  simp only [pairs, Finset.mem_sigma, Finset.mem_filter, Nat.mem_primesLE, and_assoc]

private theorem minFac_of_sorted_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p ≤ q) :
    (p * q).minFac = p := by
  apply le_antisymm (Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p q))
  have two : 2 ≤ p * q := hp.two_le.trans (Nat.le_mul_of_pos_right p hq.pos)
  have least := Nat.minFac_prime (by omega : p * q ≠ 1)
  rcases least.dvd_mul.mp (Nat.minFac_dvd (p * q)) with left | right
  · rw [(Nat.prime_dvd_prime_iff_eq least hp).mp left]
  · exact pq.trans_eq ((Nat.prime_dvd_prime_iff_eq least hq).mp right).symm

private theorem pairs_image {v r : ℕ} (cube : v < (r + 1) ^ 3) :
    roughComposites v r = (pairs v r).image pairValue := by
  ext n
  simp only [roughComposites, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
  constructor
  · rintro ⟨⟨n2, nv⟩, composite, rough⟩
    let p := n.minFac
    let q := n / p
    have pp : p.Prime := Nat.minFac_prime (by omega : n ≠ 1)
    have pn : p * q = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
    have pq : p ≤ q := Nat.minFac_le_div (by omega : 0 < n) composite
    have sqn := (Nat.mul_le_mul_left p pq).trans pn.le
    have psmall : p ≤ v.sqrt := Nat.le_sqrt.mpr (sqn.trans nv)
    have qp : q.Prime := by
      by_contra qcomp
      have q2 := pp.two_le.trans pq
      have lprime := Nat.minFac_prime (by omega : q ≠ 1)
      have factor : q.minFac ∣ n := by
        rw [← pn]
        exact dvd_mul_of_dvd_right (Nat.minFac_dvd q) p
      have lpf : p ≤ q.minFac := Nat.minFac_le_of_dvd lprime.two_le factor
      have qsq := Nat.minFac_sq_le_self (by omega : 0 < q) qcomp
      have psq : p * p ≤ q := by
        rw [pow_two] at qsq
        exact (Nat.mul_le_mul lpf lpf).trans qsq
      have cubed : p ^ 3 ≤ n := by
        rw [pow_succ, pow_two, Nat.mul_comm]
        exact (Nat.mul_le_mul_left p psq).trans pn.le
      have base : r + 1 ≤ p := by exact rough
      have huge := (Nat.pow_le_pow_left base 3).trans (cubed.trans nv)
      omega
    refine ⟨⟨p, q⟩, mem_pairs.mpr ⟨⟨psmall, pp, rough⟩, ?_⟩, pn⟩
    exact ⟨(Nat.le_div_iff_mul_le pp.pos).mpr (by simpa only [Nat.mul_comm] using pn.le.trans nv), qp, pq⟩
  · rintro ⟨⟨p, q⟩, h, rfl⟩
    obtain ⟨⟨_, pp, rough⟩, ⟨qv, qp, pq⟩⟩ := mem_pairs.mp h
    have n2 : 2 ≤ p * q := pp.two_le.trans (Nat.le_mul_of_pos_right p qp.pos)
    have nv : p * q ≤ v := by simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le pp.pos).mp qv
    exact ⟨⟨n2, nv⟩, Nat.not_prime_mul pp.ne_one qp.ne_one,
      (minFac_of_sorted_primes pp qp pq).symm ▸ rough⟩

private theorem pair_injective {v r : ℕ} {x y : Σ _ : ℕ, ℕ}
    (hx : x ∈ pairs v r) (hy : y ∈ pairs v r) (eq : pairValue x = pairValue y) : x = y := by
  rcases x with ⟨p, q⟩
  rcases y with ⟨e, f⟩
  obtain ⟨⟨_, pp, _⟩, ⟨_, qp, pq⟩⟩ := mem_pairs.mp hx
  obtain ⟨⟨_, ep, _⟩, ⟨_, fp, ef⟩⟩ := mem_pairs.mp hy
  change p * q = e * f at eq
  have pe : p = e := (minFac_of_sorted_primes pp qp pq).symm.trans
    ((congrArg Nat.minFac eq).trans (minFac_of_sorted_primes ep fp ef))
  subst e
  have qf := Nat.eq_of_mul_eq_mul_left pp.pos eq
  subst f
  rfl

def semiprimeSum (v r : ℕ) : ℕ :=
  ∑ p ∈ (v.sqrt.primesLE.filter fun p => r < p), p * (primePrefix (v / p) - primePrefix (p - 1))

private theorem inner_sum {v p : ℕ} (p0 : 0 < p) (pv : p ≤ v.sqrt) :
    ∑ q ∈ ((v / p).primesLE.filter fun q => p ≤ q), q = primePrefix (v / p) - primePrefix (p - 1) := by
  have quot : p ≤ v / p := (Nat.le_div_iff_mul_le p0).mpr (Nat.le_sqrt.mp pv)
  have subset : (p - 1).primesLE ⊆ (v / p).primesLE := by
    intro q hq
    have m := Nat.mem_primesLE.mp hq
    exact Nat.mem_primesLE.mpr ⟨by omega, m.2⟩
  have split : (v / p).primesLE.filter (fun q => p ≤ q) = (v / p).primesLE \ (p - 1).primesLE := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_sdiff, Nat.mem_primesLE]
    exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨⟨a, b⟩, fun h => by omega⟩,
      fun ⟨⟨a, b⟩, c⟩ => ⟨⟨a, b⟩, by by_contra! bad; exact c ⟨by omega, b⟩⟩⟩
  rw [split]
  have summed := Finset.sum_sdiff (f := id) subset
  simp only [id_eq] at summed
  unfold primePrefix
  omega

/-- The rough weighted sum equals the prime prefix plus exactly the semiprime correction. -/
theorem meissel {v r : ℕ} (cube : v < (r + 1) ^ 3) : S v (r + 1) = primePrefix v + semiprimeSum v r := by
  have partition : siftedTerms v (r + 1) = v.primesLE ∪ roughComposites v r := by
    ext n
    simp only [siftedTerms, roughComposites, Finset.mem_filter, Finset.mem_Icc, Finset.mem_union,
      Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨n2, nv⟩, hp | rough⟩
      · exact Or.inl ⟨nv, hp⟩
      · by_cases prime : n.Prime
        · exact Or.inl ⟨nv, prime⟩
        · exact Or.inr ⟨⟨n2, nv⟩, prime, rough⟩
    · rintro (⟨nv, hp⟩ | ⟨⟨n2, nv⟩, _, rough⟩)
      · exact ⟨⟨hp.two_le, nv⟩, Or.inl hp⟩
      · exact ⟨⟨n2, nv⟩, Or.inr rough⟩
  have disjoint : Disjoint v.primesLE (roughComposites v r) := by
    rw [Finset.disjoint_left]
    intro n hp hc
    exact (Finset.mem_filter.mp hc).2.1 (Nat.mem_primesLE.mp hp).2
  unfold S
  rw [partition, Finset.sum_union disjoint, pairs_image cube, Finset.sum_image (fun _ ha _ hb eq => pair_injective ha hb eq)]
  apply congrArg (primePrefix v + ·)
  rw [pairs, Finset.sum_sigma]
  unfold semiprimeSum
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨le, prime⟩ := Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1
  simp only [pairValue]
  rw [← Finset.mul_sum, inner_sum prime.pos le]

theorem transfer {a b r delta Sa Sb : ℕ} (cubeA : a < (r + 1) ^ 3) (cubeB : b < (r + 1) ^ 3)
    (rough : S b (r + 1) = S a (r + 1) + delta)
    (sa : semiprimeSum a r = Sa) (sb : semiprimeSum b r = Sb) :
    primes (b : ℤ) + (Sb : ℤ) = primes (a : ℤ) + (Sa : ℤ) + (delta : ℤ) := by
  rw [meissel cubeA, meissel cubeB, sa, sb] at rough
  rw [← cast_primePrefix, ← cast_primePrefix]
  exact_mod_cast rough

#print axioms meissel
#print axioms transfer

end OMA.S_mo_212985.FourthMeissel
