import CotaFinaDaRoda
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.Nat.Sqrt

namespace OMA.S_mo_212985.ConsecutiveJumpClasses

open Progress

/-- Between a positive odd discriminant above p and its translate by 8p
below p², the two discriminants cannot have a common square factor class. -/
theorem no_odd_scaled_square_jump {p D : ℕ} (prime : p.Prime) (odd_D : Odd D)
    (lower : p < D) (upper : D + 8 * p < p ^ 2) :
    ¬ ∃ d x y : ℕ, D = d * y ^ 2 ∧ D + 8 * p = d * x ^ 2 := by
  rintro ⟨d, x, y, left, right⟩
  have p_pos := prime.pos
  have odd_left : Odd (d * y ^ 2) := left ▸ odd_D
  have odd_right : Odd (d * x ^ 2) := by
    rw [← right]
    obtain ⟨k, hk⟩ := odd_iff_exists_bit1.mp odd_D
    exact odd_iff_exists_bit1.mpr ⟨k + 4 * p, by omega⟩
  have odd_d : Odd d := (Nat.odd_mul.mp odd_left).1
  have jump_dvd : d ∣ 8 * p := by
    have h := Nat.dvd_sub (show d ∣ D + 8 * p from ⟨x ^ 2, right⟩)
      (show d ∣ D from ⟨y ^ 2, left⟩)
    simpa only [Nat.add_sub_cancel_left] using h
  have coprime : d.Coprime 8 := by
    simpa using odd_d.coprime_two_right.pow_right 3
  have div_p : d ∣ p := coprime.dvd_of_dvd_mul_left jump_dvd
  have order : y < x := by
    apply (Nat.pow_lt_pow_iff_left (by decide : (2 : ℕ) ≠ 0)).mp
    apply Nat.lt_of_mul_lt_mul_left (a := d)
    rw [← left, ← right]
    omega
  have square_odd (n : ℕ) (h : Odd (n ^ 2)) : Odd n :=
    (Nat.odd_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp h
  obtain ⟨u, hu⟩ := odd_iff_exists_bit1.mp (square_odd x (Nat.odd_mul.mp odd_right).2)
  obtain ⟨v, hv⟩ := odd_iff_exists_bit1.mp (square_odd y (Nat.odd_mul.mp odd_left).2)
  let a : ℤ := (u : ℤ) - v
  let b : ℤ := (u : ℤ) + v + 1
  have a_pos : 0 < a := by dsimp [a]; omega
  have ab_order : a < b := by dsimp [a, b]; omega
  have b_pos : 0 < b := a_pos.trans ab_order
  have ux : (x : ℤ) = 2 * (u : ℤ) + 1 := by exact_mod_cast hu
  have vy : (y : ℤ) = 2 * (v : ℤ) + 1 := by exact_mod_cast hv
  have four : (x : ℤ) ^ 2 - (y : ℤ) ^ 2 = 4 * (a * b) := by
    rw [ux, vy]
    dsimp [a, b]
    ring
  have left_int : (D : ℤ) = (d : ℤ) * (y : ℤ) ^ 2 := by exact_mod_cast left
  have right_int : (D : ℤ) + 8 * (p : ℤ) = (d : ℤ) * (x : ℤ) ^ 2 := by
    exact_mod_cast right
  have jump : (d : ℤ) * ((x : ℤ) ^ 2 - (y : ℤ) ^ 2) = 8 * (p : ℤ) := by
    linear_combination left_int - right_int
  rw [four] at jump
  have factor : (d : ℤ) * (a * b) = 2 * (p : ℤ) := by nlinarith only [jump]
  rcases (Nat.dvd_prime prime).mp div_p with one | same
  · have top_sq : x ^ 2 < p ^ 2 := by simpa only [right, one, one_mul] using upper
    have x_lt := (Nat.pow_lt_pow_iff_left (by decide : (2 : ℕ) ≠ 0)).mp top_sq
    have a_lt : a < (p : ℤ) := by dsimp [a]; omega
    have b_lt : b < (p : ℤ) := by dsimp [b]; omega
    have div_fact : (p : ℤ) ∣ a * b := by
      refine ⟨2, ?_⟩
      simpa only [one, Nat.cast_one, one_mul, mul_comm (2 : ℤ) (p : ℤ)] using factor
    rcases (Nat.prime_iff_prime_int.mp prime).dvd_mul.mp div_fact with ha | hb
    · exact (not_le_of_gt a_lt) (Int.le_of_dvd a_pos ha)
    · exact (not_le_of_gt b_lt) (Int.le_of_dvd b_pos hb)
  · have pp : (p : ℤ) ≠ 0 := by omega
    have factor_two : a * b = 2 := by
      apply mul_left_cancel₀ pp
      simpa only [same, mul_comm (2 : ℤ) (p : ℤ)] using factor
    have b_le : b ≤ 2 := by
      have h := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ a by omega) b_pos.le
      linarith only [h, factor_two]
    have a_one : a = 1 := by omega
    have b_two : b = 2 := by omega
    have y_one : y = 1 := by dsimp [a, b] at a_one b_two; omega
    simp only [same, y_one, one_pow, mul_one] at left
    omega

open Lean Elab Term

local elab "base_decl " suffix:ident : term => do
  let env ← getEnv
  let declaration := `OMA.S_mo_212985.Progress ++ suffix.getId
  let names := [`BaseDaProva, `work.BaseDaProva, `outputs.BaseDaProva].map
    (fun m => mkPrivateNameCore m declaration)
  let some name := names.find? env.contains | throwError "missing declaration {declaration}"
  return mkConst name

private abbrev evalPrefix : ℕ → ℕ := base_decl primeEval

private abbrev primeFlag : ℕ → Bool := base_decl fastPrime

private theorem prime_flag (n : ℕ) : primeFlag n = true ↔ n.Prime :=
  (base_decl fastPrime_iff) n

private theorem eval_step (n : ℕ) :
    evalPrefix (n + 1) = evalPrefix n + if primeFlag (n + 1) then n + 1 else 0 := rfl

def primeDiscriminant (n : ℕ) : ℕ := 8 * evalPrefix n + 1

theorem primeDiscriminant_eq (n : ℕ) :
    (primeDiscriminant n : ℤ) = 8 * primes (n : ℤ) + 1 := by
  rw [(base_decl primeEval_eq) n]
  simp [primeDiscriminant]

private theorem prime_discriminant_step {p : ℕ} (prime : p.Prime) :
    primeDiscriminant p = primeDiscriminant (p - 1) + 8 * p := by
  have step := eval_step (p - 1)
  rw [Nat.sub_add_cancel prime.one_le, (prime_flag p).mpr prime] at step
  simp at step
  unfold primeDiscriminant
  rw [step]
  ring

private theorem le_prefix {q n : ℕ} (prime : q.Prime) (bound : q ≤ n) :
    (q : ℤ) ≤ primes (n : ℤ) := by
  unfold primes
  apply Finset.single_le_sum (f := fun z : ℤ => z) _ (Finset.mem_filter.mpr ?_)
  · intro z hz
    have lower := (Finset.mem_Icc.mp (Finset.mem_filter.mp hz).1).1
    omega
  · exact ⟨Finset.mem_Icc.mpr ⟨by exact_mod_cast prime.two_le, by exact_mod_cast bound⟩,
      by simpa using prime⟩

/-- The complete large range uses only the wheel bound and Bertrand. -/
theorem consecutive_prime_classes_large {p : ℕ} (prime : p.Prime) (large : 1000 ≤ p) :
    ¬ ∃ d x y : ℕ, primeDiscriminant (p - 1) = d * y ^ 2 ∧ primeDiscriminant p = d * x ^ 2 := by
  have ne_two : p ≠ 2 := by omega
  have odd_p := prime.odd_of_ne_two ne_two
  obtain ⟨q, hq, q_low, q_high⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (p / 2) (by omega)
  have q_below : q ≤ p - 1 := by obtain ⟨k, hk⟩ := odd_p; omega
  have above : p < primeDiscriminant (p - 1) := by
    have below := le_prefix hq q_below
    have h : (p : ℤ) < 8 * primes ((p - 1 : ℕ) : ℤ) + 1 := by omega
    rw [← primeDiscriminant_eq] at h
    exact_mod_cast h
  have below : primeDiscriminant p < p ^ 2 := by
    have wheel := TerminalBound.wheel_bound_1000 p large
    have size : (1000 : ℤ) ≤ p := by exact_mod_cast large
    have square : (1000000 : ℤ) ≤ (p : ℤ) ^ 2 := by
      nlinarith only [mul_nonneg (show 0 ≤ (p : ℤ) - 1000 by omega)
        (show 0 ≤ (p : ℤ) + 1000 by positivity)]
    have h : 8 * primes (p : ℤ) + 1 < (p : ℤ) ^ 2 := by nlinarith only [wheel, square]
    rw [← primeDiscriminant_eq] at h
    exact_mod_cast h
  have odd_d : Odd (primeDiscriminant (p - 1)) :=
    odd_iff_exists_bit1.mpr ⟨4 * evalPrefix (p - 1), by unfold primeDiscriminant; ring⟩
  have step := prime_discriminant_step prime
  rw [step] at below ⊢
  exact no_odd_scaled_square_jump prime odd_d above below

private def classCheck (p before after : ℕ) : Bool :=
  decide (primeFlag p = false ∨
    (Nat.sqrt ((8 * before + 1) * (8 * after + 1))) ^ 2 ≠ (8 * before + 1) * (8 * after + 1))

private def scan : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, n, before, after => classCheck n before after
  | k + 1, n, before, after => classCheck n before after &&
      scan k (n + 1) after (after + if primeFlag (n + 1) then n + 1 else 0)

private theorem scan_covers (k n p : ℕ) (lo : n ≤ p) (hi : p ≤ n + k)
    (passed : scan k n (evalPrefix (n - 1)) (evalPrefix n) = true) :
    classCheck p (evalPrefix (p - 1)) (evalPrefix p) = true := by
  induction k generalizing n with
  | zero => simpa [scan, show p = n by omega] using passed
  | succ k ih =>
    have parts := Bool.and_eq_true_iff.mp passed
    rcases eq_or_lt_of_le lo with same | later
    · simpa [same] using parts.1
    · apply ih (n + 1) (by omega) (by omega)
      change scan k (n + 1) (evalPrefix n) (evalPrefix (n + 1)) = true
      rw [eval_step]
      exact parts.2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
private theorem small_scan : scan 999 0 0 0 = true := by decide +kernel

theorem consecutive_prime_classes_small {p : ℕ} (prime : p.Prime) (small : p < 1000) :
    ¬ ∃ d x y : ℕ, primeDiscriminant (p - 1) = d * y ^ 2 ∧ primeDiscriminant p = d * x ^ 2 := by
  have pass := scan_covers 999 0 p (Nat.zero_le _) (by omega) small_scan
  have not_square :
      (Nat.sqrt (primeDiscriminant (p - 1) * primeDiscriminant p)) ^ 2 ≠
        primeDiscriminant (p - 1) * primeDiscriminant p := by
    have check := of_decide_eq_true pass
    rcases check with impossible | good
    · rw [(prime_flag p).mpr prime] at impossible
      contradiction
    · exact good
  rintro ⟨d, x, y, left, right⟩
  have product : primeDiscriminant (p - 1) * primeDiscriminant p = (d * y * x) ^ 2 := by
    rw [left, right]
    ring
  rw [product, Nat.sqrt_eq'] at not_square
  exact not_square rfl

/-- The consecutive official prime prefix discriminants have distinct
squarefree parts. No common natural scaling factor is possible. -/
theorem consecutive_prime_classes_distinct {p : ℕ} (prime : p.Prime) :
    ¬ ∃ d x y : ℕ,
      8 * primes ((p - 1 : ℕ) : ℤ) + 1 = (d : ℤ) * (y : ℤ) ^ 2 ∧
        8 * primes (p : ℤ) + 1 = (d : ℤ) * (x : ℤ) ^ 2 := by
  rintro ⟨d, x, y, left, right⟩
  rw [← primeDiscriminant_eq] at left right
  have witness : ∃ d x y : ℕ, primeDiscriminant (p - 1) = d * y ^ 2 ∧
      primeDiscriminant p = d * x ^ 2 :=
    ⟨d, x, y, by exact_mod_cast left, by exact_mod_cast right⟩
  rcases lt_or_ge p 1000 with small | large
  · exact consecutive_prime_classes_small prime small witness
  · exact consecutive_prime_classes_large prime large witness

#print axioms no_odd_scaled_square_jump
#print axioms consecutive_prime_classes_large
#print axioms consecutive_prime_classes_small
#print axioms consecutive_prime_classes_distinct

end OMA.S_mo_212985.ConsecutiveJumpClasses
