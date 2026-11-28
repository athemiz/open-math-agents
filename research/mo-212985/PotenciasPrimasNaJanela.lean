import CertificadoOito
import CotaPonderadaDosPrimos

namespace OMA.S_mo_212985.TerminalPrimePower

open Progress BitSieve
open Lean Elab Term Tactic

set_option maxRecDepth 160000
set_option maxHeartbeats 0

private def checkedDeclaration (modules : List Name) (name : Name) : TermElabM Expr := do
  let env ← getEnv
  let names := modules.map (fun modName => mkPrivateNameCore modName name)
  let some result := names.find? env.contains | throwError "missing certificate declaration {name}"
  return mkConst result

local elab "base_decl " suffix:ident : term =>
  checkedDeclaration [`BaseDaProva, `work.BaseDaProva, `outputs.BaseDaProva]
    (`OMA.S_mo_212985.Progress ++ suffix.getId)

local elab "four_decl " suffix:ident : term =>
  checkedDeclaration [`CertificadoQuatro, `work.CertificadoQuatro, `outputs.CertificadoQuatro]
    (`OMA.S_mo_212985.BitSieve.Certified ++ suffix.getId)

-- The kernel checks the numerical equality by reducing the two sides.
local elab "kernel_rfl" : tactic => do
  let goal ← getMainGoal
  match ← goal.getType with
  | .app (.app (.app (.const ``Eq us) α) _) rhs =>
      goal.assign (mkApp2 (mkConst ``Eq.refl us) α rhs)
      replaceMainGoal []
  | _ => throwError "expected an equality"

private def allowedSmall (s : ℕ) : Bool :=
  decide (s = 0 ∨ s = 10 ∨ s = 28 ∨ s = 133386 ∨ (Nat.sqrt (8 * s + 1)) ^ 2 ≠ 8 * s + 1)

private theorem initial : Checked allowedSmall 64 501 := by
  refine ⟨by decide +kernel, ?_⟩
  have small : ∀ n : Fin 65, allowedSmall ((base_decl primeEval) n) = true := by decide +kernel
  intro n hn
  rw [(base_decl primeEval_eq) n, Int.toNat_natCast]
  exact small ⟨n, by omega⟩

private def bits1327 : ℕ := 0x3ebffbaefafbaffffbfeffefafbeeffefefbeffbfbfebffffefbefefbeebbfffefaffaffbebfebeeffefbfbefbbffefbeefeffbfbbffffbaefffbaefffbfebaffaffeffbffeefeefbfbbefbfbfefeffbfbeeffebefbaffbffaefbebefbfefafbeffbeffffaffefbbfbbfbffbaefefbbebfebfefeefefbbefbfbeebfefbffeebbffeffaefafbefbfebeebbffbffaebfebefbbefaffafbbffeebaefefbbebb

private def bits3114 : ℕ := 0x7dffffdf77ff7dffdfddfff77f7fd7ffffff5f7ddfff7ff7fdfdf7dff7f7fffddf7f7ddfff7fff5df5ffdff7ffddfdff5ff7d77f7dd77df7f75ff7ffdffddfdfffd7ff7ffffdf5f77f7fdffff7fffffddf7f7ff7ddfff7df7ff7ddf5df7ffdf77d7dfffff5ffddf7dfdd7fff7f75fffdfdf77fffff7fffdfdff5df5fffd7ff7fd75ffdf7fdfff7fd7fdf7f75df7f7dfffff5fffd7fffdf7dffdff5d77dfff7fff7f7ff7fdffd77dffff7df7dfdff5ffdff5dfffffd77dffffdff7d7dd7ddfff77f77f7ddf7ff7f7ff7ff7dd75ff7ff7d77f7dd77ffdff7fffdfdf7dffffffff

private theorem checked1327 : Checked allowedSmall 1327 133386 :=
  extend_binary_segment (a := 64) (offset := 0) (k := 1263) (subMask := bits1327)
    (four_decl rows_64_4032_ok) (by decide) (by decide) (by decide) (four_decl whole_64_bits)
    (by decide) initial (by kernel_rfl) (by kernel_rfl)

private theorem checked3114 : Checked allowedSmall 3114 633492 :=
  extend_binary_segment (a := 64) (offset := 1263) (k := 1787) (subMask := bits3114)
    (four_decl rows_64_4032_ok) (by decide) (by decide) (by decide) (four_decl whole_64_bits)
    (by decide) checked1327 (by kernel_rfl) (by kernel_rfl)

private def bits8539 : ℕ := 0x2ffbefeffeffffffffbefffbbffafbbffffffebfefefbfefffffeffefbffeebbffeefbffffbeebfebfeffff

private theorem checked8539 : Checked allowed 8539 4218060 :=
  extend_binary_segment (a := 4096) (offset := 4096) (k := 347) (subMask := bits8539)
    (four_decl rows_4096_262144_ok) (by decide) (by decide) (by decide) (four_decl whole_4096_bits)
    (by decide) (four_decl checked_8192) (by kernel_rfl) (by kernel_rfl)

private def bits1207429 : ℕ := 0xffefffbfffbfbfffbffbfbffbffbeebfffbfffffbfbfeffefffbffbffffffffffffbffbffeffaefbffeefffbffffffffbbefbfffffefffffbefffffffefffffffffffffffffeffffffefffbfffeffffbfefeebeffefbffbfefeffaffbfbbfffffffffeffffbfffffffbeefffbfefffbfefffffffeffffbffbeffefffeffffffbfffbfbefffffefbeffffbbffbffffffef

private theorem checked1207429 : Checked allowed 1207429 54047322253 :=
  extend_binary_segment (a := 1052672) (offset := 153600) (k := 1157) (subMask := bits1207429)
    (four_decl rows_4096_262144_ok) (by decide) (by decide) (by decide) (four_decl whole_1052672_bits)
    (by decide) (four_decl checked_1206272) (by kernel_rfl) (by kernel_rfl)

private theorem prime_sum_strict {a p : ℕ} (pp : p.Prime) (earlier : a < p) :
    primes (a : ℤ) < primes (p : ℤ) := by
  rw [primes_eq_sum_primesLE, primes_eq_sum_primesLE]
  have subset : Nat.primesLE a ⊆ Nat.primesLE p := by
    intro n hn
    obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.mp hn
    exact Nat.mem_primesLE.mpr ⟨hle.trans earlier.le, hprime⟩
  exact Finset.sum_lt_sum_of_subset subset (Nat.mem_primesLE.mpr ⟨le_rfl, pp⟩)
    (fun h => (Nat.not_le_of_gt earlier) (Nat.le_of_mem_primesLE h)) (by exact_mod_cast pp.pos)
    (fun n _ _ => Int.natCast_nonneg n)

private theorem triangular_index_injective : Function.Injective (fun n : ℕ => total (n : ℤ)) := by
  have increasing : StrictMono (fun n : ℕ => total (n : ℤ)) := by
    intro a b hab
    have hlt : (a : ℤ) < b := by exact_mod_cast hab
    have first := mul_le_mul_of_nonneg_left (show (a : ℤ) + 1 ≤ b + 1 by omega)
      (Int.natCast_nonneg a)
    have second := mul_lt_mul_of_pos_right hlt (show (0 : ℤ) < b + 1 by positivity)
    linarith only [twice_total a, twice_total b, first, second]
  exact increasing.injective

private theorem total_from_value {n s : ℕ} (value : n * (n + 1) = 2 * s) : total (n : ℤ) = s := by
  have valueZ : (n : ℤ) * (n + 1) = 2 * (s : ℤ) := by exact_mod_cast value
  linarith only [twice_total n, valueZ]

private theorem indices_from_sum {p t a u s : ℕ} (pp : p.Prime) (ap : a.Prime)
    (hit : total (t : ℤ) = primes (p : ℤ)) (value : primes (p : ℤ) = s)
    (known : primes (a : ℤ) = s) (tri : u * (u + 1) = 2 * s) : p = a ∧ t = u := by
  refine ⟨?_, triangular_index_injective (hit.trans (value.trans (total_from_value tri).symm))⟩
  rcases lt_trichotomy p a with earlier | same | later
  · have strict := prime_sum_strict ap earlier
    omega
  · exact same
  · have strict := prime_sum_strict pp later
    omega

/-- The five triangular prime prefixes through `2^23`, with both indices. -/
theorem triangular_prime_prefixes_to_two_pow23 {p t : ℕ} (pp : p.Prime) (cap : p ≤ 2 ^ 23)
    (hit : total (t : ℤ) = primes (p : ℤ)) :
    (p = 5 ∧ t = 4) ∨ (p = 11 ∧ t = 7) ∨ (p = 1327 ∧ t = 516) ∨
      (p = 8539 ∧ t = 2904) ∨ (p = 1207429 ∧ t = 328777) := by
  let s := (base_decl primeEval) p
  have value : primes (p : ℤ) = (s : ℤ) := (base_decl primeEval_eq) p
  have square : (2 * t + 1) ^ 2 = 8 * s + 1 := by
    exact_mod_cast (show (2 * (t : ℤ) + 1) ^ 2 = 8 * (s : ℤ) + 1 by
      nlinarith only [twice_total t, hit, value])
  have values : s = 10 ∨ s = 28 ∨ s = 133386 ∨ s = 4218060 ∨ s = 54047322253 := by
    by_cases small : p ≤ 3114
    · have test := checked3114.2 p small
      rw [value, Int.toNat_natCast] at test
      have tests : s = 0 ∨ s = 10 ∨ s = 28 ∨ s = 133386 := by
        simpa only [allowedSmall, decide_eq_true_eq, ← square, Nat.sqrt_eq', ne_self_iff_false,
          or_false] using test
      have positive : primes (0 : ℤ) < primes (p : ℤ) := prime_sum_strict pp pp.pos
      have zero : primes (0 : ℤ) = 0 := by decide
      rw [zero, value] at positive
      omega
    have prev := (base_decl prefix_1000003)
    by_cases medium : p ≤ 1000003
    · have test := prev.2 p (by omega) medium
      change decide (s < 615069 ∨ s = 4218060 ∨ (Nat.sqrt (8 * s + 1)) ^ 2 ≠ 8 * s + 1) = true at test
      have tests : s < 615069 ∨ s = 4218060 := by
        simpa only [decide_eq_true_eq, ← square, Nat.sqrt_eq', ne_self_iff_false, or_false] using test
      have strict : primes (3114 : ℤ) < primes (p : ℤ) := prime_sum_strict pp (by omega : 3114 < p)
      have first : primes (3114 : ℤ) = 633492 := checked3114.1.symm
      rw [first, value] at strict
      omega
    · have test := Certified.Eight.checked_endpoint.2 p cap
      rw [value, Int.toNat_natCast] at test
      have tests : s ≤ 37551402026 ∨ s = 54047322253 := by
        simpa only [allowed, decide_eq_true_eq, Nat.mul_comm s 8, ← square, Nat.sqrt_eq',
          ne_self_iff_false, or_false] using test
      have strict : primes (1000003 : ℤ) < primes (p : ℤ) :=
        prime_sum_strict pp (by omega : 1000003 < p)
      have first : primes (1000003 : ℤ) = 37551402026 := by
        have eq := (base_decl primeEval_eq) 1000003
        rw [prev.1] at eq
        exact eq
      rw [first, value] at strict
      omega
  rcases values with h | h | h | h | h
  · exact Or.inl (indices_from_sum (s := 10) pp (by norm_num) hit (by rw [value, h]) (by decide) (by decide))
  · exact Or.inr (Or.inl (indices_from_sum (s := 28) pp (by norm_num) hit (by rw [value, h])
      (by decide) (by decide)))
  · exact Or.inr (Or.inr (Or.inl (indices_from_sum (s := 133386) pp (by norm_num) hit (by rw [value, h])
      checked1327.1.symm (by decide))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (indices_from_sum (s := 4218060) pp (by norm_num) hit (by rw [value, h])
      checked8539.1.symm (by decide)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (indices_from_sum (s := 54047322253) pp (by norm_num) hit (by rw [value, h])
      checked1207429.1.symm (by decide)))))

private theorem not_prime_power_two_mod_four {n r k : ℕ} (large : 2 < n) (rem : n % 4 = 2)
    (hr : r.Prime) : (n : ℤ) ≠ (r : ℤ) ^ k := by
  intro eq
  have en : n = r ^ k := by exact_mod_cast eq
  have hd : 2 ∣ r ^ k := by rw [← en]; omega
  have r2 := Nat.prime_eq_prime_of_dvd_pow Nat.prime_two hr hd
  subst r
  have exponent : 2 ≤ k := by
    by_contra! small
    interval_cases k <;> norm_num at en <;> omega
  have divisible : 4 ∣ n := by
    rw [en]
    exact Nat.pow_dvd_pow 2 exponent
  omega

private theorem nonprime_sum_from_prime {p s v : ℕ} (primeSum : primes (p : ℤ) = s)
    (totalSum : p * (p + 1) = 2 * (s + v)) : others (p : ℤ) = v := by
  have totalZ : (p : ℤ) * (p + 1) = 2 * ((s : ℤ) + v) := by exact_mod_cast totalSum
  linarith only [twice_total p, partition (p : ℤ), primeSum, totalZ]

/-- Through `2^23`, a triangular prime prefix with prime-power nonprime sum
can occur only at `(p,t)=(5,4)`. -/
theorem prime_power_triangle_prefix_small {p t r k : ℕ} (pp : p.Prime) (cap : p ≤ 2 ^ 23)
    (hit : total (t : ℤ) = primes (p : ℤ)) (hr : r.Prime) (power : others (p : ℤ) = (r : ℤ) ^ k) :
    p = 5 ∧ t = 4 := by
  rcases triangular_prime_prefixes_to_two_pow23 pp cap hit with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h
  · have h : others (11 : ℤ) = 38 := by decide
    exact (not_prime_power_two_mod_four (n := 38) (by decide) (by decide) hr (h.symm.trans power)).elim
  · have h : others (1327 : ℤ) = 747742 := nonprime_sum_from_prime checked1327.1.symm (by decide)
    exact (not_prime_power_two_mod_four (n := 747742) (by decide) (by decide) hr
      (h.symm.trans power)).elim
  · have h : others (8539 : ℤ) = 32243470 := nonprime_sum_from_prime checked8539.1.symm (by decide)
    exact (not_prime_power_two_mod_four (n := 32243470) (by decide) (by decide) hr
      (h.symm.trans power)).elim
  · have h : others (1207429 : ℤ) = 674895676482 :=
      nonprime_sum_from_prime checked1207429.1.symm (by decide)
    exact (not_prime_power_two_mod_four (n := 674895676482) (by decide) (by decide) hr
      (h.symm.trans power)).elim

end OMA.S_mo_212985.TerminalPrimePower

#print axioms OMA.S_mo_212985.TerminalPrimePower.triangular_prime_prefixes_to_two_pow23
#print axioms OMA.S_mo_212985.TerminalPrimePower.prime_power_triangle_prefix_small
