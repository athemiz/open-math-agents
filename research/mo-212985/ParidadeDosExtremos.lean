import DoisExtremosDaPotenciaPrima
import PotenciasPrimasNaJanela
import ParidadeDaContagemPrima
import ReindexacaoDeDivisores

namespace OMA.S_mo_212985.TerminalParity

open Progress TerminalPrimePower

/-- Only the even prime distinguishes the parity of the prime sum and the prime count. -/
theorem prime_sum_add_one_zmod_two {n : ℕ} (hn : 2 ≤ n) :
    ((primes (n : ℤ) : ℤ) : ZMod 2) + 1 = (n.primeCounting : ZMod 2) := by
  classical
  let s := Nat.primesLE n
  have h2 : 2 ∈ s := Nat.mem_primesLE.mpr ⟨hn, Nat.prime_two⟩
  have eraseSum : ∑ q ∈ s.erase 2, (q : ZMod 2) = ((s.erase 2).card : ZMod 2) := by
    calc ∑ q ∈ s.erase 2, (q : ZMod 2) = ∑ _q ∈ s.erase 2, (1 : ZMod 2) := by
           apply Finset.sum_congr rfl
           intro q hq
           have h := Finset.mem_erase.mp hq
           exact ZMod.natCast_eq_one_iff_odd.mpr ((Nat.mem_primesLE.mp h.2).2.odd_of_ne_two h.1)
         _ = _ := by simp
  have split := Finset.sum_erase_add s (fun q : ℕ => (q : ZMod 2)) h2
  have card := congrArg (fun a : ℕ => (a : ZMod 2)) (Finset.card_erase_add_one h2)
  rw [primes_eq_sum_primesLE, ← Nat.primesLE_card_eq_primeCounting]
  push_cast
  change (∑ q ∈ s, (q : ZMod 2)) + 1 = (s.card : ZMod 2)
  rw [← split, eraseSum]
  change ((s.erase 2).card : ZMod 2) + ((2 : ℕ) : ZMod 2) + 1 = (s.card : ZMod 2)
  rw [show ((2 : ℕ) : ZMod 2) = 0 by decide, add_zero]
  simpa only [Nat.cast_add, Nat.cast_one] using card

/-- The sum over squarefree divisors of the two factors, ready for exact evaluation. -/
def pairCountModTwo (n : ℕ) : ZMod 2 :=
  ∑ d ∈ Finset.Icc 1 n.sqrt, ∑ k ∈ Finset.Icc 1 (n.sqrt / d),
    (n / (d * d) / k - k) • (if Squarefree d then (1 : ZMod 2) else 0)

theorem prime_count_eq_pair_count_sub_higher (n : ℕ) :
    (n.primeCounting : ZMod 2) = pairCountModTwo n - (higherPrimePowerCount n : ZMod 2) := by
  rw [prime_counting_zmod_two, pairCountModTwo, ← sum_divisor_pairs]
  simp only [sum_squarefree_gcd_zmod_two]

private theorem odd_triangle_excludes {t p value : ℕ} (hp : 2 ≤ p)
    (countOdd : (p.primeCounting : ZMod 2) = 1)
    (triangle : (t : ℤ) * (t + 1) = 2 * (value : ℤ)) (odd : (value : ZMod 2) = 1) :
    total (t : ℤ) ≠ primes (p : ℤ) := by
  intro hit
  have hv : total (t : ℤ) = (value : ℤ) := by linarith only [twice_total t, triangle]
  have bad := prime_sum_add_one_zmod_two hp
  rw [countOdd, ← hit, hv] at bad
  push_cast at bad
  rw [odd] at bad
  exact (by decide : ¬((1 : ZMod 2) + 1 = 1)) bad

/-- Two finite prime-count parities suffice for the unrestricted complementary prime-power classification. -/
theorem prime_power_classification_of_two_counts
    (firstOdd : ((35872267 : ℕ).primeCounting : ZMod 2) = 1)
    (secondOdd : ((235357947067 : ℕ).primeCounting : ZMod 2) = 1)
    {p t r k : ℕ} (pp : p.Prime) (ht : 1 ≤ t)
    (hit : total (t : ℤ) = primes (p : ℤ))
    (hr : r.Prime) (power : others (p : ℤ) = (r : ℤ)^k) :
    p = 5 ∧ t = 4 := by
  by_cases small : p ≤ 2^23
  · exact prime_power_triangle_prefix_small pp small hit hr power
  · obtain ⟨_, linear, h | h⟩ := terminal_prime_power_two_endpoints pp (by omega) ht hit hr power
    · subst p
      have tval : t = 7174453 := by omega
      subst t
      exact (odd_triangle_excludes (value := 25736391511831) (by decide) firstOdd (by norm_num)
        (by decide) hit).elim
    · subst p
      have tval : t = 47071589413 := by omega
      subst t
      exact (odd_triangle_excludes (value := 1107867264956562636991) (by decide) secondOdd (by norm_num)
        (by decide) hit).elim

end OMA.S_mo_212985.TerminalParity

#print axioms OMA.S_mo_212985.TerminalParity.prime_power_classification_of_two_counts
