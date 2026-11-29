import CotaPonderadaDosPrimos
import Mathlib.Data.Nat.Factorization.PrimePow

namespace OMA.S_mo_212985.TriangularPrimeDifferences

open Progress TerminalPrimePower

noncomputable def difference (a b : ℕ) : ℕ := (total (b : ℤ) - total (a : ℤ)).toNat

private theorem triangle_sub {a b : ℕ} :
    2 * (total (b : ℤ) - total (a : ℤ)) =
      ((b : ℤ) - a) * ((b : ℤ) + a + 1) := by
  nlinarith only [twice_total b, twice_total a]

theorem difference_cast {a b : ℕ} (order : a ≤ b) :
    (difference a b : ℤ) = total (b : ℤ) - total (a : ℤ) := by
  apply Int.toNat_of_nonneg
  have nonneg := mul_nonneg (show 0 ≤ (b : ℤ) - a by omega)
    (show 0 ≤ (b : ℤ) + a + 1 by positivity)
  linarith only [nonneg, triangle_sub (a := a) (b := b)]

private theorem difference_product {a b : ℕ} (order : a ≤ b) :
    2 * difference a b = (b-a)*(b+a+1) := by
  exact_mod_cast (show (2 : ℤ) * (difference a b : ℤ) =
      ((b-a : ℕ) : ℤ) * ((b+a+1 : ℕ) : ℤ) by
    rw [difference_cast order, Nat.cast_sub order]
    push_cast
    exact triangle_sub)

private theorem ne_prime_of_product {S x y : ℕ} (hx : 1 < x) (hy : 1 < y)
    (product : S = x*y) : ¬ S.Prime := by
  intro prime
  have divides : x ∣ S := ⟨y, product⟩
  rcases prime.eq_one_or_self_of_dvd x divides with eq | eq
  · omega
  · have grows := Nat.mul_lt_mul_of_pos_left hy (show 0 < x by omega)
    rw [Nat.mul_one, ← product, ← eq] at grows
    exact (lt_irrefl x) grows

/-- For gaps of at least three, both factors in the half-product exceed one. -/
theorem difference_composite {a b : ℕ} (gap : a+3 ≤ b) :
    2 ≤ difference a b ∧ ¬ (difference a b).Prime := by
  have product := difference_product (show a ≤ b by omega)
  let d := b-a
  let A := b+a+1
  have dlo : 3 ≤ d := by dsimp [d]; omega
  have Alo : 3 ≤ A := by dsimp [A]; omega
  change 2 * difference a b = d*A at product
  rcases opposite_parity (show a ≤ b by omega) with ⟨he, _⟩ | ⟨_, he⟩
  · obtain ⟨x, hx⟩ := he.two_dvd
    change d = 2*x at hx
    rw [hx, Nat.mul_assoc] at product
    have eq : difference a b = x*A := by omega
    have lo : 2 ≤ x := by omega
    exact ⟨eq ▸ (Nat.le_mul_of_pos_right x (by omega)).trans' lo,
      ne_prime_of_product (by omega) (by omega) eq⟩
  · obtain ⟨y, hy⟩ := he.two_dvd
    change A = 2*y at hy
    rw [hy, show d * (2*y)=2*(d*y) by ring] at product
    have eq : difference a b = d*y := by omega
    have lo : 2 ≤ y := by omega
    exact ⟨eq ▸ (Nat.le_mul_of_pos_right d (by omega)).trans' (by omega),
      ne_prime_of_product (by omega) (by omega) eq⟩

/-- Classify the possible positions of prime-power differences of triangular numbers. -/
theorem prime_power_difference_forms {a b l e : ℕ} (gap : a+3 ≤ b) (hl : l.Prime)
    (power : difference a b = l^e) :
    3 ≤ l ∧ ∃ u k : ℕ, 0 < u ∧ l^u ∣ 2*a+1 ∧ difference a b = l^(2*u+k) ∧
      ((b-a = l^u ∧ 2*a+1+l^u = 2*l^u*l^k) ∨
       (b-a = 2*l^u ∧ 0 < k ∧ 2*a+1+2*l^u = l^u*l^k)) := by
  let d := b-a
  let A := b+a+1
  have dlo : 3 ≤ d := by dsimp [d]; omega
  have order : d < A := by dsimp [d, A]; omega
  have Asum : A = d+(2*a+1) := by dsimp [d, A]; omega
  have product : d*A = 2*l^e := by
    change (b-a)*(b+a+1) = _
    rw [← difference_product (show a ≤ b by omega), power]
  rcases opposite_parity (show a ≤ b by omega) with ⟨he, ho⟩ | ⟨ho, he⟩
  · obtain ⟨u,v,hu,hv,l3⟩ := even_odd_factors_of_prime_power he ho (show 2 < A by omega) hl product
    change d = 2*l^u at hu
    change A = l^v at hv
    have upos : 0 < u := by
      by_contra! hz
      have eq : u=0 := by omega
      simp [eq] at hu
      omega
    have uv : u < v := by
      by_contra! vu
      have small := Nat.pow_le_pow_right hl.pos vu
      omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le uv.le
    rw [pow_add] at hv
    have kpos : 0 < k := by omega
    have eq : 2*a+1+2*l^u = l^u*l^k := by omega
    have whole : l^u ∣ 2*a+1+2*l^u := by rw [eq]; exact dvd_mul_right _ _
    have dvd : l^u ∣ 2*a+1 := by
      have sub := Nat.dvd_sub whole (dvd_mul_left (l^u) 2)
      rwa [show 2*a+1+2*l^u-2*l^u = 2*a+1 by omega] at sub
    have dp := difference_product (show a ≤ b by omega)
    change 2*difference a b = d*A at dp
    rw [hu, hv, show 2*l^u*(l^u*l^k)=2*(l^(2*u+k)) by
      rw [show 2*u+k=u+(u+k) by omega, pow_add, pow_add]; ring] at dp
    exact ⟨l3, u, k, upos, dvd, by omega, Or.inr ⟨hu, kpos, eq⟩⟩
  · have flipped : A*d = 2*l^e := (Nat.mul_comm A d).trans product
    obtain ⟨v,u,hv,hu,l3⟩ :=
      even_odd_factors_of_prime_power he ho (show 2 < d by omega) hl flipped
    change A = 2*l^v at hv
    change d = l^u at hu
    have upos : 0 < u := by
      by_contra! hz
      have eq : u=0 := by omega
      simp [eq] at hu
      omega
    have uv : u ≤ v := by
      by_contra! vu
      have huge := three_mul_pow_le l3 vu
      have pos : 0 < l^v := pow_pos hl.pos _
      omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le uv
    rw [pow_add] at hv
    have eq : 2*a+1+l^u = 2*l^u*l^k := by rw [Nat.mul_assoc]; omega
    have whole : l^u ∣ 2*a+1+l^u := by rw [eq]; exact ⟨2*l^k, by ring⟩
    have dvd : l^u ∣ 2*a+1 := by
      have sub := Nat.dvd_sub whole (dvd_refl (l^u))
      rwa [show 2*a+1+l^u-l^u = 2*a+1 by omega] at sub
    have dp := difference_product (show a ≤ b by omega)
    change 2*difference a b = d*A at dp
    rw [hu, hv, show l^u*(2*(l^u*l^k))=2*(l^(2*u+k)) by
      rw [show 2*u+k=u+(u+k) by omega, pow_add, pow_add]; ring] at dp
    exact ⟨l3, u, k, upos, dvd, by omega, Or.inl ⟨hu, eq⟩⟩

theorem prime_power_difference_bound {a b : ℕ} (gap : a+3 ≤ b)
    (power : IsPrimePow (difference a b)) : b ≤ 5*a+2 := by
  obtain ⟨l,e,hl,_,pow⟩ := (isPrimePow_nat_iff _).mp power
  obtain ⟨_,u,_,_,dvd,_,forms⟩ := prime_power_difference_forms gap hl pow.symm
  have le : l^u ≤ 2*a+1 := Nat.le_of_dvd (by omega) dvd
  rcases forms with ⟨odd, _⟩ | ⟨even, _⟩ <;> omega

theorem difference_not_power_of_two {a b e : ℕ} (gap : a+3 ≤ b) :
    difference a b ≠ 2^e := by
  intro h
  have impossible := (prime_power_difference_forms gap Nat.prime_two h).1
  omega

private theorem primes_mono_nat {p q : ℕ} (pq : p ≤ q) :
    primes (p : ℤ) ≤ primes (q : ℤ) := by
  rw [primes_eq_sum_primesLE, primes_eq_sum_primesLE]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n hn
    obtain ⟨le, hp⟩ := Nat.mem_primesLE.mp hn
    exact Nat.mem_primesLE.mpr ⟨le.trans pq, hp⟩
  · intro n _ _
    positivity

private theorem last_prime_le_prefix_difference {p q : ℕ} (hq : q.Prime) (pq : p < q) :
    (q : ℤ) ≤ primes (q : ℤ) - primes (p : ℤ) := by
  rw [primes_eq_sum_primesLE, primes_eq_sum_primesLE]
  have fresh : q ∉ Nat.primesLE p := fun h => pq.not_ge (Nat.mem_primesLE.mp h).1
  have subset : insert q (Nat.primesLE p) ⊆ Nat.primesLE q := by
    intro n hn
    rcases Finset.mem_insert.mp hn with rfl | hin
    · exact Nat.mem_primesLE.mpr ⟨le_rfl, hq⟩
    · obtain ⟨le, hp⟩ := Nat.mem_primesLE.mp hin
      exact Nat.mem_primesLE.mpr ⟨le.trans pq.le, hp⟩
  have bound := Finset.sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ => (n : ℤ))
    subset (fun _ _ _ => by positivity)
  rw [Finset.sum_insert fresh] at bound
  linarith only [bound]

private theorem index_of_value {t n : ℕ} (eq : total (t : ℤ) = total (n : ℤ)) : t=n := by
  have factor : ((t : ℤ)-n)*((t : ℤ)+n+1)=0 := by
    nlinarith only [twice_total t, twice_total n, eq]
  rcases mul_eq_zero.mp factor with h | h <;> omega

private theorem before_eleven : ∀ p : Fin 11, (p : ℕ).Prime →
    primes ((p : ℕ) : ℤ) = 2 ∨ primes ((p : ℕ) : ℤ) = 5 ∨
    primes ((p : ℕ) : ℤ) = 10 ∨ primes ((p : ℕ) : ℤ) = 17 := by decide +kernel

/-- Two actual triangular prime prefixes have index separation at least three. -/
theorem index_gap_of_prime_prefixes {a b p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p < q)
    (first : total (a : ℤ) = primes (p : ℤ)) (last : total (b : ℤ) = primes (q : ℤ)) :
    a+3 ≤ b := by
  have gap := last_prime_le_prefix_difference hq pq
  rw [← first, ← last] at gap
  have lt : a < b := by
    by_contra! h
    have product := mul_nonpos_of_nonpos_of_nonneg (show (b : ℤ)-a ≤ 0 by omega)
      (show 0 ≤ (b : ℤ)+a+1 by positivity)
    have qpos : (0 : ℤ) < q := by exact_mod_cast hq.pos
    linarith only [gap, product, triangle_sub (a := a) (b := b), qpos]
  rcases prime_triangular_root b q hq last with size | ⟨q5, five⟩ | ⟨q11, eleven⟩
  · by_contra! near
    have two : (b : ℤ)-a ≤ 2 := by omega
    have sum : (b : ℤ)+a+1 ≤ 2*(b : ℤ) := by omega
    have prod := mul_le_mul two sum (by positivity : 0 ≤ (b : ℤ)+a+1) (by norm_num : (0 : ℤ) ≤ 2)
    have sizeZ : 2*(b : ℤ)+1 < q := by exact_mod_cast size
    linarith only [gap, prod, triangle_sub (a := a) (b := b), sizeZ]
  · have hb : b=4 := index_of_value (last.trans (five.trans (by decide)))
    have abound : a < 4 := by omega
    have pmin := hp.two_le
    have p2 : p = 2 ∨ p = 3 ∨ p = 4 := by omega
    rcases p2 with rfl | rfl | rfl
    · have v : primes ((2 : ℕ) : ℤ) = 2 := by decide
      have ta := twice_total a
      rw [first, v] at ta
      interval_cases a <;> norm_num at ta
    · have v : primes ((3 : ℕ) : ℤ) = 5 := by decide
      have ta := twice_total a
      rw [first, v] at ta
      interval_cases a <;> norm_num at ta
    · exact ((by decide : ¬Nat.Prime 4) hp).elim
  · have hb : b=7 := index_of_value (last.trans (eleven.trans (by decide)))
    have abound : a < 7 := by omega
    have small := before_eleven ⟨p, by omega⟩ hp
    change primes (p : ℤ) = 2 ∨ primes (p : ℤ) = 5 ∨
      primes (p : ℤ) = 10 ∨ primes (p : ℤ) = 17 at small
    have ta := twice_total a
    rw [first] at ta
    interval_cases a <;> norm_num at ta <;> omega

private theorem anchor_28_finite : ∀ b : Fin 38, 10 ≤ (b : ℕ) →
    (difference 7 b).primeFactors.card = 1 → (b : ℕ) = 10 ∨ (b : ℕ) = 17 := by
  decide +kernel

private theorem anchor_10_finite : ∀ b : Fin 23, 7 ≤ (b : ℕ) →
    (difference 4 b).primeFactors.card = 1 → (b : ℕ) = 13 ∨ (b : ℕ) = 22 := by
  decide +kernel

private theorem no_at_consecutive_bracket {lo hi : ℕ} {Y : ℤ} (hlo : primes (lo : ℤ) < Y)
    (hhi : Y < primes (hi : ℤ)) (adj : ∀ p : ℕ, lo < p → p < hi → ¬ p.Prime)
    {p : ℕ} (hp : p.Prime) (eq : Y = primes (p : ℤ)) : False := by
  have l : lo < p := by
    by_contra! h
    exact (primes_mono_nat h).not_gt (eq ▸ hlo)
  have h : p < hi := by
    by_contra! h
    exact (primes_mono_nat h).not_gt (eq ▸ hhi)
  exact adj p l h hp

/-- A triangular prime prefix above 28 differs from 28 by a number with two distinct prime divisors. -/
theorem difference_from_28_has_two_prime_divisors {b p : ℕ} (hp : p.Prime) (above : 11 < p)
    (hit : total (b : ℤ) = primes (p : ℤ)) : (difference 7 b).primeFactors.Nontrivial := by
  have gap := index_gap_of_prime_prefixes (p := 11) (a := 7) (by decide) hp above (by decide) hit
  have low := (difference_composite gap).1
  apply (Nat.not_isPrimePow_iff_nontrivial_of_two_le low).mp
  intro power
  have cap := prime_power_difference_bound gap power
  have bcert := anchor_28_finite ⟨b, by omega⟩ gap (isPrimePow_iff_card_primeFactors_eq_one.mp power)
  change b=10 ∨ b=17 at bcert
  rcases bcert with rfl | rfl
  · have eq : (55 : ℤ) = primes (p : ℤ) := (by decide : (55 : ℤ) = total (10 : ℕ)).trans hit
    exact no_at_consecutive_bracket (lo := 13) (hi := 17) (by decide) (by decide)
      (fun r l h => by interval_cases r <;> decide) hp eq
  · have eq : (153 : ℤ) = primes (p : ℤ) := (by decide : (153 : ℤ) = total (17 : ℕ)).trans hit
    exact no_at_consecutive_bracket (lo := 29) (hi := 31) (by decide) (by decide)
      (fun r l h => by interval_cases r; decide) hp eq

/-- A triangular prime prefix above 10 differs from 10 by a number with two distinct prime divisors. -/
theorem difference_from_10_has_two_prime_divisors {b p : ℕ} (hp : p.Prime) (above : 5 < p)
    (hit : total (b : ℤ) = primes (p : ℤ)) : (difference 4 b).primeFactors.Nontrivial := by
  have gap := index_gap_of_prime_prefixes (p := 5) (a := 4) (by decide) hp above (by decide) hit
  have low := (difference_composite gap).1
  apply (Nat.not_isPrimePow_iff_nontrivial_of_two_le low).mp
  intro power
  have cap := prime_power_difference_bound gap power
  have bcert := anchor_10_finite ⟨b, by omega⟩ gap (isPrimePow_iff_card_primeFactors_eq_one.mp power)
  change b=13 ∨ b=22 at bcert
  rcases bcert with rfl | rfl
  · have eq : (91 : ℤ) = primes (p : ℤ) := (by decide : (91 : ℤ) = total (13 : ℕ)).trans hit
    exact no_at_consecutive_bracket (lo := 19) (hi := 23) (by decide) (by decide)
      (fun r l h => by interval_cases r <;> decide) hp eq
  · have eq : (253 : ℤ) = primes (p : ℤ) := (by decide : (253 : ℤ) = total (22 : ℕ)).trans hit
    exact no_at_consecutive_bracket (lo := 41) (hi := 43) (by decide) (by decide)
      (fun r l h => by interval_cases r; decide) hp eq

#print axioms prime_power_difference_forms
#print axioms prime_power_difference_bound
#print axioms difference_not_power_of_two
#print axioms index_gap_of_prime_prefixes
#print axioms difference_from_28_has_two_prime_divisors
#print axioms difference_from_10_has_two_prime_divisors

end OMA.S_mo_212985.TriangularPrimeDifferences
