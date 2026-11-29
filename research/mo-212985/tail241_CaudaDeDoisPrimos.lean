import PrimoAnteriorDaSomaTriangular
import CotaPonderadaDosPrimos
import PrimoTerminalDivisorDaSoma

namespace OMA.S_mo_212985.TwoPrimeTail

open Progress TerminalBound TerminalPrimePower

private def value (p : ℕ) : ℕ := ∑ r ∈ Nat.primesLE p, r

private theorem value_cast (p : ℕ) : primes (p : ℤ) = (value p : ℤ) := by
  rw [primes_eq_sum_primesLE]
  simp [value]

private theorem odd_total (m : ℕ) : (∑ i ∈ Finset.range m, (2*i+1)) = m^2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; ring

private theorem odd_prefix_bound {q : ℕ} (hq : q.Prime) (odd : q ≠ 2) :
    4 * value q ≤ (q+1)^2+4 := by
  obtain ⟨m, hm⟩ := hq.odd_of_ne_two odd
  let oddEmbedding : ℕ ↪ ℕ :=
    ⟨fun i => 2*i+1, by intro i j e; change 2*i+1 = 2*j+1 at e; omega⟩
  let odds := (Finset.range (m+1)).map oddEmbedding
  have sub : insert 1 (Nat.primesLE q) ⊆ insert 2 odds := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hpr
    · exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨0, by simp, rfl⟩)
    obtain ⟨rle, rprime⟩ := Nat.mem_primesLE.mp hpr
    by_cases he : r = 2
    · exact Finset.mem_insert.mpr (Or.inl he)
    obtain ⟨j,hj⟩ := rprime.odd_of_ne_two he
    apply Finset.mem_insert_of_mem
    exact Finset.mem_map.mpr ⟨j, Finset.mem_range.mpr (by omega), hj.symm⟩
  have one : (1 : ℕ) ∉ Nat.primesLE q := by
    intro inside
    exact Nat.not_prime_one (Nat.mem_primesLE.mp inside).2
  have two : (2 : ℕ) ∉ odds := by
    intro inside
    obtain ⟨i,_,eq⟩ := Finset.mem_map.mp inside
    change 2*i+1=2 at eq
    omega
  have bound := Finset.sum_le_sum_of_subset (f := fun i : ℕ => i) sub
  rw [Finset.sum_insert one, Finset.sum_insert two] at bound
  have sum_odd : (∑ i ∈ odds, i) = (m+1)^2 := by
    rw [show odds = (Finset.range (m+1)).map oddEmbedding from rfl, Finset.sum_map]
    exact odd_total (m+1)
  rw [sum_odd] at bound
  change 1 + value q ≤ 2 + (m+1)^2 at bound
  calc
    4 * value q ≤ 4*((m+1)^2+1) := by nlinarith only [bound]
    _ = (q+1)^2+4 := by rw [hm]; ring

private theorem adjacent_values {q r : ℕ} (hr : r.Prime) (h : IsPreviousPrime q r) :
    value r = value q + r := by
  have same : Nat.primesLE r = insert r (Nat.primesLE q) := by
    ext z
    simp only [Nat.mem_primesLE, Finset.mem_insert]
    constructor
    · rintro ⟨le, hp⟩
      by_cases eq : z = r
      · exact Or.inl eq
      · exact Or.inr ⟨h.2.2 z hp (lt_of_le_of_ne le eq), hp⟩
    · rintro (rfl | ⟨le, hp⟩)
      · exact ⟨le_rfl, hr⟩
      · exact ⟨le.trans h.2.1.le, hp⟩
  have fresh : r ∉ Nat.primesLE q := fun hz => h.2.1.not_ge (Nat.mem_primesLE.mp hz).1
  simp only [value, same, Finset.sum_insert fresh, add_comm]

private theorem adjacent_size {q r : ℕ} (hr : r.Prime) (h : IsPreviousPrime q r) :
    r + 1 ≤ 2*q := by
  obtain ⟨u, hu, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul q h.1.ne_zero
  have rle : r ≤ u := by
    by_contra! before
    exact hlo.not_ge (h.2.2 u hu before)
  have q2 := h.1.two_le
  have order := h.2.1
  obtain ⟨i, hi⟩ := hr.odd_of_ne_two (by omega)
  omega

private theorem triangular_divisor_index {q p t : ℕ} (hq : q.Prime) (hp : p.Prime)
    (triangle : 2*value p = t*(t+1)) (divides : q ∣ value p) : q ≤ t+1 := by
  have pval : p ≤ value p := by
    exact Finset.single_le_sum (f := fun n : ℕ => n) (fun _ _ => Nat.zero_le _)
      (Nat.mem_primesLE.mpr ⟨le_rfl, hp⟩)
  have positive : 0 < t := by
    by_contra! low
    have ht : t = 0 := by omega
    simp [ht] at triangle
    have := hp.two_le
    omega
  have factors : q ∣ t*(t+1) := triangle ▸ dvd_mul_of_dvd_right divides 2
  rcases hq.dvd_mul.mp factors with h | h
  · exact (Nat.le_of_dvd positive h).trans (Nat.le_succ _)
  · exact Nat.le_of_dvd (Nat.succ_pos _) h

theorem prime_divisor_le_triangular_index_succ {q p t : ℕ} (hq : q.Prime) (hp : p.Prime)
    (hit : primes (p : ℤ) = total (t : ℤ)) (divides : (q : ℤ) ∣ primes (p : ℤ)) :
    q ≤ t+1 := by
  have triZ : 2 * (value p : ℤ) = (t : ℤ)*((t : ℤ)+1) := by
    rw [← value_cast, hit, twice_total]
  have tri : 2*value p = t*(t+1) := by exact_mod_cast triZ
  have dvd : q ∣ value p := by rw [value_cast] at divides; exact_mod_cast divides
  exact triangular_divisor_index hq hp tri dvd

/-- If an earlier prime divides a triangular prime prefix, the whole actual tail
has to pay for the complementary prefix through that prime, less the prime itself. -/
theorem prefix_tail_lower {q p t : ℕ} (hq : q.Prime) (hp : p.Prime)
    (hit : primes (p : ℤ) = total (t : ℤ)) (divides : (q : ℤ) ∣ primes (p : ℤ)) :
    others (q : ℤ) - (q : ℤ) ≤ primes (p : ℤ) - primes (q : ℤ) := by
  have qle : (q : ℤ) ≤ (t : ℤ)+1 := by
    exact_mod_cast prime_divisor_le_triangular_index_succ hq hp hit divides
  have product : ((q : ℤ)-1)*q ≤ (t : ℤ)*((t : ℤ)+1) :=
    mul_le_mul (by omega) qle (by positivity) (by positivity)
  nlinarith only [product, twice_total q, twice_total t, partition (q : ℤ), hit]

/-- A quantitative tail constraint for any odd prime divisor of a triangular prime prefix. -/
theorem prime_divisor_tail_constraint {q p t : ℕ} (hq : q.Prime) (hp : p.Prime) (odd : q ≠ 2)
    (hit : primes (p : ℤ) = total (t : ℤ)) (divides : (q : ℤ) ∣ primes (p : ℤ)) :
    (q : ℤ)^2 - 4*(q : ℤ) - 5 ≤ 4*(primes (p : ℤ) - primes (q : ℤ)) := by
  have low := prefix_tail_lower hq hp hit divides
  have parityBound : 4 * primes (q : ℤ) ≤ ((q : ℤ)+1)^2+4 := by
    rw [value_cast]
    exact_mod_cast odd_prefix_bound hq odd
  nlinarith only [low, parityBound, twice_total q, partition (q : ℤ)]

/-- At a sufficiently large triangular prime prefix, every prime divisor is below half the terminal prime. -/
theorem prime_divisor_below_half {q p t : ℕ} (hq : q.Prime) (hp : p.Prime)
    (large : 1000 ≤ p) (hit : primes (p : ℤ) = total (t : ℤ))
    (divides : (q : ℤ) ∣ primes (p : ℤ)) : 2*q < p := by
  by_contra! h
  have hZ : (p : ℤ) ≤ 2*(q : ℤ) := by exact_mod_cast h
  have p1000 : (1000 : ℤ) ≤ p := by exact_mod_cast large
  have square : (p : ℤ)^2 ≤ (2*(q : ℤ))^2 := pow_le_pow_left₀ (by positivity) hZ 2
  have gap : 0 < (q : ℤ)*(17*(q : ℤ)-125) := mul_pos (by omega) (by omega)
  have tail := prefix_tail_lower hq hp hit divides
  have lower : ((q : ℤ)-1)*q ≤ 2*primes (p : ℤ) := by
    nlinarith only [tail, twice_total q, partition (q : ℤ)]
  nlinarith only [lower, wheel_bound_1000 p large, square, gap]

/-- At a triple with a positive prime prefix at the lower endpoint, all prime divisors
of its value lie at or before that endpoint. -/
theorem prime_divisor_le_lower_cut {q p t b : ℕ} (hq : q.Prime) (hp : p.Prime)
    (hit : primes (p : ℤ) = total (t : ℤ)) (lower : others (b : ℤ) = primes (p : ℤ))
    (positive : 0 < primes (b : ℤ)) (divides : (q : ℤ) ∣ primes (p : ℤ)) : q ≤ b := by
  have qle := prime_divisor_le_triangular_index_succ hq hp hit divides
  have lt : t < b := by
    by_contra! h
    have hZ : (b : ℤ) ≤ t := by exact_mod_cast h
    have product : (b : ℤ)*((b : ℤ)+1) ≤ (t : ℤ)*((t : ℤ)+1) :=
      mul_le_mul hZ (by omega) (by positivity) (by positivity)
    nlinarith only [product, twice_total b, twice_total t, hit, lower, positive, partition (b : ℤ)]
  omega

private theorem two_tail_large_impossible {q r p t : ℕ} (hp : p.Prime)
    (hqr : IsPreviousPrime q r) (hrp : IsPreviousPrime r p) (large : 29 ≤ q)
    (triangle : 2*value p = t*(t+1)) (dvd : q ∣ value p) : False := by
  have qle := triangular_divisor_index hqr.1 hp triangle dvd
  have rsize := adjacent_size hrp.1 hqr
  have psize := adjacent_size hp hrp
  have tail : (value p : ℤ) = (value q : ℤ) + r + p := by
    rw [adjacent_values hp hrp, adjacent_values hrp.1 hqr]
    simp only [Nat.cast_add]
  have oddBound : 4*(value q : ℤ) ≤ ((q : ℤ)+1)^2+4 := by
    exact_mod_cast odd_prefix_bound hqr.1 (by omega)
  have lower : ((q : ℤ)-1)*q ≤ (t : ℤ)*((t : ℤ)+1) := by
    have le : (q : ℤ) ≤ (t : ℤ)+1 := by exact_mod_cast qle
    exact mul_le_mul (by omega) le (by positivity) (by positivity)
  have triZ : 2*(value p : ℤ) = (t : ℤ)*((t : ℤ)+1) := by exact_mod_cast triangle
  have tailCap : (r : ℤ)+(p : ℤ) ≤ 6*(q : ℤ)-4 := by omega
  have qlarge : (29 : ℤ) ≤ q := by exact_mod_cast large
  have gap : 0 < (q : ℤ)*((q : ℤ)-28)+11 := by
    have prod := mul_nonneg (show (0 : ℤ) ≤ q by positivity) (show 0 ≤ (q : ℤ)-28 by omega)
    omega
  nlinarith only [oddBound, tail, lower, triZ, tailCap, gap]

private abbrev previousFin (q p : Fin 32) : Prop :=
  (q : ℕ).Prime ∧ q < p ∧ ∀ r : Fin 32, (r : ℕ).Prime → r < p → r ≤ q

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem small_control : ∀ p : Fin 32, (p : ℕ).Prime →
    ∀ r : Fin 32, previousFin r p → ∀ q : Fin 32, previousFin q r →
    (q : ℕ) ∣ value (p : ℕ) → (q : ℕ)=2 ∧ (r : ℕ)=3 ∧ (p : ℕ)=5 := by
  decide +kernel

private theorem small_bound {q r p : ℕ} (hqr : IsPreviousPrime q r) (hrp : IsPreviousPrime r p)
    (qsmall : q < 29) : p < 32 := by
  have rle : r ≤ 29 := by
    by_contra! after
    exact (Nat.not_le_of_lt qsmall) (hqr.2.2 29 (by decide) after)
  by_contra! after
  have := hrp.2.2 31 (by decide) (by omega)
  omega

/-- The divisor two positions before a triangular prime prefix determines the prefix of value 10. -/
theorem second_previous_prime_dvd_triangular_prefix {q r p t : ℕ} (hp : p.Prime)
    (hqr : IsPreviousPrime q r) (hrp : IsPreviousPrime r p)
    (hit : primes (p : ℤ) = total (t : ℤ)) (divides : (q : ℤ) ∣ primes (p : ℤ)) :
    q=2 ∧ r=3 ∧ p=5 ∧ t=4 ∧ primes (p : ℤ)=10 := by
  have triZ : 2 * (value p : ℤ) = (t : ℤ)*((t : ℤ)+1) := by
    rw [← value_cast, hit, twice_total]
  have tri : 2*value p = t*(t+1) := by exact_mod_cast triZ
  have dvd : q ∣ value p := by rw [value_cast] at divides; exact_mod_cast divides
  have low : q < 29 := by
    by_contra! large
    exact two_tail_large_impossible hp hqr hrp large tri dvd
  let pFin : Fin 32 := ⟨p, small_bound hqr hrp low⟩
  let rFin : Fin 32 := ⟨r, hrp.2.1.trans pFin.isLt⟩
  let qFin : Fin 32 := ⟨q, hqr.2.1.trans rFin.isLt⟩
  have prevR : previousFin rFin pFin := ⟨hrp.1, hrp.2.1, fun i => hrp.2.2 i⟩
  have prevQ : previousFin qFin rFin := ⟨hqr.1, hqr.2.1, fun i => hqr.2.2 i⟩
  obtain ⟨hq, hr, hp'⟩ := small_control pFin hp rFin prevR qFin prevQ dvd
  change q=2 at hq
  change r=3 at hr
  change p=5 at hp'
  subst q r p
  have y : primes ((5 : ℕ) : ℤ) = 10 := by decide +kernel
  have twice := twice_total t
  rw [← hit, y] at twice
  have fact : ((t : ℤ)-4)*((t : ℤ)+5)=0 := by nlinarith only [twice]
  have tz : (t : ℤ)=4 := by rcases mul_eq_zero.mp fact with f | f <;> omega
  exact ⟨rfl, rfl, rfl, by exact_mod_cast tz, y⟩

theorem second_previous_prime_divides_iff {q r p t : ℕ} (hp : p.Prime)
    (hqr : IsPreviousPrime q r) (hrp : IsPreviousPrime r p)
    (hit : primes (p : ℤ) = total (t : ℤ)) :
    (q : ℤ) ∣ primes (p : ℤ) ↔ q=2 ∧ r=3 ∧ p=5 ∧ t=4 := by
  constructor
  · intro divides
    obtain ⟨hq, hr, hp', ht, _⟩ := second_previous_prime_dvd_triangular_prefix hp hqr hrp hit divides
    exact ⟨hq, hr, hp', ht⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    decide +kernel

/-- Such a divisor is impossible in a triple overlap, since 10 lies between C(5) and C(6). -/
theorem second_previous_prime_not_dvd_at_a_triple {q r p t : ℕ} {b : ℤ} (hp : p.Prime)
    (hqr : IsPreviousPrime q r) (hrp : IsPreviousPrime r p)
    (hit : primes (p : ℤ) = total (t : ℤ)) (lower : others b = primes (p : ℤ)) :
    ¬ (q : ℤ) ∣ primes (p : ℤ) := by
  intro divides
  obtain ⟨_, _, h5, _, _⟩ := second_previous_prime_dvd_triangular_prefix hp hqr hrp hit divides
  subst p
  exact (UpperTerminalDivisor.no_divisor_at_a_triple (p := 5) (t := 4)
    (by decide) (by decide) lower) (by decide)

#print axioms second_previous_prime_dvd_triangular_prefix
#print axioms second_previous_prime_divides_iff
#print axioms second_previous_prime_not_dvd_at_a_triple
#print axioms prime_divisor_tail_constraint
#print axioms prime_divisor_below_half
#print axioms prime_divisor_le_lower_cut

end OMA.S_mo_212985.TwoPrimeTail
