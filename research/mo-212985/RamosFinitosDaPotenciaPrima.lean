import CotaPonderadaDosPrimos
import CertificadoQuatro
import Mathlib.Tactic.ReduceModChar

namespace OMA.S_mo_212985.TerminalPrimePower

open Progress

/-- The prime-power factor shapes also determine the two centered indices. -/
theorem terminal_prime_power_centered_shapes {p t r k : ℕ} (large : 1000 ≤ p)
    (index : 2 * t < p) (hit : total (t : ℤ) = primes (p : ℤ)) (hr : r.Prime)
    (power : others (p : ℤ) = (r : ℤ) ^ k) :
    (r = 3 ∧ ∃ i : ℕ, 2 * p + 1 = 5 * 3 ^ i ∧ 2 * t + 1 = 3 ^ i) ∨
    (∃ i : ℕ, 2 * p + 1 = 3 * r ^ i ∧ 2 * t + 1 = r ^ i) ∨
    (r = 5 ∧ ∃ i : ℕ, 2 * p + 1 = 7 * 5 ^ i ∧ 2 * t + 1 = 3 * 5 ^ i) := by
  have htp : t ≤ p := by omega
  have product : (2 : ℤ) * (r : ℤ) ^ k = ((p - t : ℕ) : ℤ) * ((p + t + 1 : ℕ) : ℤ) := by
    rw [← power, Nat.cast_sub htp, Nat.cast_add, Nat.cast_add, Nat.cast_one]
    nlinarith only [twice_total p, twice_total t, partition (p : ℤ), hit]
  have product_nat : 2 * r ^ k = (p - t) * (p + t + 1) := by exact_mod_cast product
  rcases prime_power_close_factor_shapes (by omega) (by omega) (by omega)
    (opposite_parity htp) product_nat hr rfl with ⟨r3, i, low, high⟩ | ⟨i, low, high⟩ | ⟨r5, i, low, high⟩
  · rw [pow_succ] at high
    exact Or.inl ⟨r3, i, by omega, by omega⟩
  · exact Or.inr (Or.inl ⟨i, by omega, by omega⟩)
  · rw [pow_succ] at high
    exact Or.inr (Or.inr ⟨r5, i, by omega, by omega⟩)

private def fiveEndpoint (i : ℕ) : ℕ := (7 * 5 ^ i - 1) / 2

private theorem five_small_checks : ∀ i : Fin 9,
    (fiveEndpoint i).Prime → 1000 ≤ fiveEndpoint i → fiveEndpoint i = 10937 := by
  rintro ⟨i, bound⟩ pp large
  change (fiveEndpoint i).Prime at pp
  change 1000 ≤ fiveEndpoint i at large
  change fiveEndpoint i = 10937
  interval_cases i
  all_goals try norm_num [fiveEndpoint] at pp
  all_goals try norm_num [fiveEndpoint] at large
  all_goals norm_num [fiveEndpoint]

private theorem five_endpoint_small {p i : ℕ} (pp : p.Prime) (large : 1000 ≤ p)
    (small : p < 2 ^ 22) (form : 2 * p + 1 = 7 * 5 ^ i) : p = 10937 := by
  have exponent : i < 9 := by
    by_contra! ge
    have lower : (5 : ℕ) ^ 9 ≤ 5 ^ i := Nat.pow_le_pow_right (by decide) ge
    norm_num at lower small
    omega
  have hp : p = fiveEndpoint i := by unfold fiveEndpoint; omega
  rw [hp] at pp large ⊢
  exact five_small_checks ⟨i, exponent⟩ pp large

open Lean Elab Tactic

-- Reuse the earlier kernel certificate at the next convenient checkpoint.
local elab "old_prefix_anchor" : tactic => do
  let env ← getEnv
  let name := `OMA.S_mo_212985.BitSieve.Certified.checked_12288
  let names := [`CertificadoQuatro, `work.CertificadoQuatro, `outputs.CertificadoQuatro].map
    (fun modName => mkPrivateNameCore modName name)
  let some anchor := names.find? env.contains | throwError "missing CertificadoQuatro checkpoint"
  let goal ← getMainGoal
  goal.assign (mkConst anchor)
  replaceMainGoal []

private theorem prime_sum_10937 : primes (10937 : ℤ) < 10986328 := by
  have known : BitSieve.Checked BitSieve.allowed 12288 8411098 := by old_prefix_anchor
  have knownSum : (8411098 : ℤ) = primes (12288 : ℤ) := known.1
  have upper : primes (10937 : ℤ) ≤ primes (12288 : ℤ) := by
    change primes ((10937 : ℕ) : ℤ) ≤ primes ((12288 : ℕ) : ℤ)
    rw [primes_eq_sum_primesLE, primes_eq_sum_primesLE]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n hn
      obtain ⟨bound, prime⟩ := Nat.mem_primesLE.mp hn
      exact Nat.mem_primesLE.mpr ⟨bound.trans (by decide), prime⟩
    · intro n _ _
      exact Int.natCast_nonneg n
  linarith only [upper, knownSum]

/-- The ratio `5/2` is impossible at a triangular prime prefix with prime index at least 1000. -/
theorem no_terminal_ratio_five_halves {p t r k : ℕ} (pp : p.Prime) (large : 1000 ≤ p)
    (hit : total (t : ℤ) = primes (p : ℤ)) (hr : r.Prime)
    (power : others (p : ℤ) = (r : ℤ) ^ k) (ratio : 3 * p = 7 * t + 2) : False := by
  have ht : 1 ≤ t := by omega
  by_cases high : 2 ^ 22 ≤ p
  · exact no_linear_ratio_five_halves_large ht high hit ratio
  have small : p < 2 ^ 22 := by omega
  rcases terminal_prime_power_centered_shapes large (by omega) hit hr power with
    ⟨_, i, peq, teq⟩ | ⟨i, peq, teq⟩ | ⟨_, i, peq, _⟩
  · omega
  · omega
  · have hp := five_endpoint_small pp large small peq
    have hti : t = 4687 := by omega
    subst p
    subst t
    have actual := twice_total 4687
    norm_num at actual
    have hitZ : total (4687 : ℤ) = primes (10937 : ℤ) := hit
    linarith only [prime_sum_10937, hitZ, actual]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
/-- A kernel-checked Fermat sieve for the prime endpoints in the ratio `3/2` branch. -/
theorem three_branch_fermat_survivors {p i : ℕ} (pp : p.Prime)
    (large : 2 ^ 23 < p) (small : p < 2 ^ 100) (form : 2 * p + 1 = 5 * 3 ^ i) :
    p = 35872267 ∨ p = 235357947067 ∨ p = 7385781766377084246607 := by
  have lo : 14 ≤ i := by
    by_contra! h
    have upper : (3 : ℕ) ^ i ≤ 3 ^ 13 := Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at upper large
    omega
  have hi : i ≤ 62 := by
    by_contra! h
    have lower : (3 : ℕ) ^ 63 ≤ 3 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at lower small
    omega
  have aboveTwo : 2 < p := (by decide : 2 ≤ (2 : ℕ) ^ 23).trans_lt large
  have cop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two pp).mpr aboveTwo.ne
  have fermat := Nat.ModEq.pow_card_sub_one_eq_one pp cop
  have modular : (2 : ZMod p) ^ (p - 1) = 1 := by
    have f := (ZMod.natCast_eq_natCast_iff (2 ^ (p - 1)) 1 p).mpr fermat
    exact_mod_cast f
  have representation : p = (5 * 3 ^ i - 1) / 2 := by omega
  rw [representation] at modular ⊢
  interval_cases i <;> norm_num at modular ⊢
  all_goals
    reduce_mod_char at modular
    have impossible := congrArg ZMod.val modular
    norm_num [ZMod.val_ofNat, ZMod.val_natCast, ZMod.val_one_eq_one_mod] at impossible

/-- With ratio `3/2`, the three Fermat survivors are the only possible indices
between the certified prefix window and the weighted bound. -/
theorem terminal_ratio_three_halves_survivors {p t r k : ℕ} (pp : p.Prime)
    (large : 2 ^ 23 < p) (small : p < 2 ^ 100) (hit : total (t : ℤ) = primes (p : ℤ))
    (hr : r.Prime) (power : others (p : ℤ) = (r : ℤ) ^ k) (ratio : p = 5 * t + 2) :
    r = 3 ∧ (p = 35872267 ∨ p = 235357947067 ∨ p = 7385781766377084246607) := by
  have threshold : 1000 ≤ p := (by decide : 1000 ≤ (2 : ℕ) ^ 23).trans large.le
  rcases terminal_prime_power_centered_shapes threshold (by omega) hit hr power with
    ⟨r3, i, peq, _⟩ | ⟨i, peq, teq⟩ | ⟨_, i, peq, teq⟩
  · exact ⟨r3, three_branch_fermat_survivors pp large small peq⟩
  · omega
  · omega

end OMA.S_mo_212985.TerminalPrimePower

#print axioms OMA.S_mo_212985.TerminalPrimePower.terminal_prime_power_centered_shapes
#print axioms OMA.S_mo_212985.TerminalPrimePower.no_terminal_ratio_five_halves
#print axioms OMA.S_mo_212985.TerminalPrimePower.three_branch_fermat_survivors
#print axioms OMA.S_mo_212985.TerminalPrimePower.terminal_ratio_three_halves_survivors
