import RestoNoUltimoPrimo

namespace OMA.S_mo_212985.TerminalRemainder

open Progress TwoSquareTest

private def small_trial (n : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => decide (n % (k+2) ≠ 0) && small_trial n k

private theorem small_trial_iff (n k : ℕ) :
    small_trial n k = true ↔ ∀ m, 2 ≤ m → m ≤ k+1 → ¬m ∣ n := by
  induction k with
  | zero =>
    simp only [small_trial, true_iff]
    omega
  | succ k ih =>
    simp only [small_trial, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro ⟨last, prev⟩ m hm hhi
      rcases eq_or_lt_of_le hhi with eq | lt
      · subst m
        exact fun h => last (Nat.mod_eq_zero_of_dvd h)
      · exact prev m hm (by omega)
    · intro h
      exact ⟨fun hz => h (k+2) (by omega) (by omega) (Nat.dvd_of_mod_eq_zero hz),
        fun m hm hhi => h m hm (by omega)⟩

private def small_fast_prime (n : ℕ) : Bool :=
  decide (2 ≤ n) && small_trial n (n.sqrt-1)

private theorem small_fast_prime_iff (n : ℕ) : small_fast_prime n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt, small_fast_prime, Bool.and_eq_true, decide_eq_true_eq, small_trial_iff]
  constructor <;> rintro ⟨h, H⟩ <;> refine ⟨h, fun m hm hhi => H m hm ?_⟩ <;> omega

private theorem exact_prime_step (n : ℕ) :
    primes ((n+1 : ℕ) : ℤ) = primes (n : ℤ) + (if (n+1).Prime then (n : ℤ)+1 else 0) := by
  by_cases hz : n = 0
  · subst n
    decide
  have interval : Finset.Icc (2 : ℤ) ((n : ℤ)+1) =
    insert ((n : ℤ)+1) (Finset.Icc 2 (n : ℤ)) := by
    ext z
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have fresh : ((n : ℤ)+1) ∉
      (Finset.Icc 2 (n : ℤ)).filter (fun z => z.toNat.Prime) := by simp
  have eq : ((n : ℤ)+1).toNat = n+1 := by omega
  simp only [Nat.cast_add, Nat.cast_one, primes, interval, Finset.filter_insert, eq]
  by_cases hp : (n+1).Prime
  · simp [hp, Finset.sum_insert fresh]; omega
  · simp [hp]

private def prefix_eval : ℕ → ℕ
  | 0 => 0
  | n+1 => prefix_eval n + (if small_fast_prime (n+1) then n+1 else 0)

private theorem prefix_eval_eq (n : ℕ) : primes (n : ℤ) = (prefix_eval n : ℤ) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [exact_prime_step, ih]
    simp only [prefix_eval, Nat.cast_add]
    by_cases hp : (n+1).Prime
    · rw [if_pos hp, if_pos ((small_fast_prime_iff _).mpr hp)]
      push_cast
      rfl
    · rw [if_neg hp, if_neg (fun hp' => hp ((small_fast_prime_iff _).mp hp'))]
      simp

private theorem total_eval (n : ℕ) : total (n : ℤ) = ((n : ℤ) * (n+1)) / 2 := by
  have h := twice_total n
  omega

private theorem others_eval (n : ℕ) :
    others (n : ℤ) = ((n : ℤ) * (n+1)) / 2 - (prefix_eval n : ℤ) := by
  have h := partition (n : ℤ)
  rw [prefix_eval_eq, total_eval] at h
  omega

private theorem prefix_mono : Monotone (fun n : ℕ => primes (n : ℤ)) := by
  apply monotone_nat_of_le_succ
  intro n
  have h := (LargeFactorCut.prime_increment_bounds n).1
  omega

private theorem others_at_prime (n : ℕ) (hp : (n + 1).Prime) :
    others ((n + 1 : ℕ) : ℤ) = others (n : ℤ) := by
  unfold others
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext z
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.cast_add, Nat.cast_one]
  constructor
  · rintro ⟨⟨lo, hi⟩, composite⟩
    refine ⟨⟨lo, ?_⟩, composite⟩
    by_contra! larger
    have eq : z.toNat = n + 1 := by omega
    exact composite (eq ▸ hp)
  · rintro ⟨⟨lo, hi⟩, composite⟩
    exact ⟨⟨lo, by omega⟩, composite⟩

private theorem nonprime_representation {y : ℤ} (positive : 0 < y)
    (hit : ∃ b : ℕ, others (b : ℤ) = y) :
    ∃ b : ℕ, ¬b.Prime ∧ others (b : ℤ) = y := by
  have exact_sum : others ((Nat.find hit : ℕ) : ℤ) = y := Nat.find_spec hit
  cases hb : Nat.find hit with
  | zero =>
      rw [hb, show others (0 : ℕ) = 0 by decide] at exact_sum
      omega
  | succ n =>
      rw [hb] at exact_sum
      refine ⟨n + 1, ?_, exact_sum⟩
      intro pp
      have prev : n < Nat.find hit := by omega
      exact Nat.find_min hit prev ((others_at_prime n pp).symm.trans exact_sum)

private theorem span_from_interval {p hi a b : ℕ} {value : ℤ}
    (le_hi : p ≤ hi) (span : a + b ≤ p)
    (at_hi : primes (hi : ℤ) = value)
    (at_a : value ≤ total (a : ℤ)) (at_b : value ≤ others (b : ℤ)) :
    triangleEnd (primes (p : ℤ)) + endpoint (primes (p : ℤ)) ≤ p := by
  have prefix_le := prefix_mono le_hi
  change primes (p : ℤ) ≤ primes (hi : ℤ) at prefix_le
  rw [at_hi] at prefix_le
  exact sum_endpoints_of_caps (prefix_le.trans at_a) (prefix_le.trans at_b) span

private theorem remainder_at_data {p a b : ℕ} {y r : ℤ}
    (prime_sum : primes (p : ℤ) = y)
    (at0 : total (a : ℤ) < y) (at1 : y ≤ total ((a + 1 : ℕ) : ℤ))
    (bt0 : others (b : ℤ) < y) (bt1 : y ≤ others ((b + 1 : ℕ) : ℤ))
    (residue : total ((a + 1 : ℕ) : ℤ) + others ((b + 1 : ℕ) : ℤ) - 2*y = r) :
    remainderValue (primes (p : ℤ)) = r := by
  rw [prime_sum, remainder_at at0 at1 bt0 bt1]
  exact residue


set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

-- The two predecessor indices in each row are A−1 and B−1.
-- The kernel checks the prime sum, both pairs of caps, and the residue.

theorem remainder_at_2 : remainderValue (primes (2 : ℕ)) = 4 :=
  remainder_at_data (p := 2) (a := 1) (b := 3) (y := 2)
    (by rw [prefix_eval_eq]; decide +kernel)
    (by rw [total_eval]; decide +kernel) (by rw [total_eval]; decide +kernel)
    (by rw [others_eval]; decide +kernel) (by rw [others_eval]; decide +kernel)
    (by rw [total_eval, others_eval]; decide +kernel)

private theorem remainder_at_3 : remainderValue (primes (3 : ℕ)) = 1 :=
  remainder_at_data (p := 3) (a := 2) (b := 3) (y := 5)
    (by rw [prefix_eval_eq]; decide +kernel)
    (by rw [total_eval]; decide +kernel) (by rw [total_eval]; decide +kernel)
    (by rw [others_eval]; decide +kernel) (by rw [others_eval]; decide +kernel)
    (by rw [total_eval, others_eval]; decide +kernel)

private theorem remainder_at_5 : remainderValue (primes (5 : ℕ)) = 1 :=
  remainder_at_data (p := 5) (a := 3) (b := 5) (y := 10)
    (by rw [prefix_eval_eq]; decide +kernel)
    (by rw [total_eval]; decide +kernel) (by rw [total_eval]; decide +kernel)
    (by rw [others_eval]; decide +kernel) (by rw [others_eval]; decide +kernel)
    (by rw [total_eval, others_eval]; decide +kernel)

private theorem remainder_at_7 : remainderValue (primes (7 : ℕ)) = 6 :=
  remainder_at_data (p := 7) (a := 5) (b := 7) (y := 17)
    (by rw [prefix_eval_eq]; decide +kernel)
    (by rw [total_eval]; decide +kernel) (by rw [total_eval]; decide +kernel)
    (by rw [others_eval]; decide +kernel) (by rw [others_eval]; decide +kernel)
    (by rw [total_eval, others_eval]; decide +kernel)

theorem remainder_at_11 : remainderValue (primes (11 : ℕ)) = 0 :=
  remainder_at_data (p := 11) (a := 6) (b := 8) (y := 28)
    (by rw [prefix_eval_eq]; decide +kernel)
    (by rw [total_eval]; decide +kernel) (by rw [total_eval]; decide +kernel)
    (by rw [others_eval]; decide +kernel) (by rw [others_eval]; decide +kernel)
    (by rw [total_eval, others_eval]; decide +kernel)

theorem remainder_at_13 : remainderValue (primes (13 : ℕ)) = 13 :=
  remainder_at_data (p := 13) (a := 8) (b := 11) (y := 41)
    (by rw [prefix_eval_eq]; decide +kernel)
    (by rw [total_eval]; decide +kernel) (by rw [total_eval]; decide +kernel)
    (by rw [others_eval]; decide +kernel) (by rw [others_eval]; decide +kernel)
    (by rw [total_eval, others_eval]; decide +kernel)

private theorem remainder_at_17 : remainderValue (primes (17 : ℕ)) = 14 :=
  remainder_at_data (p := 17) (a := 10) (b := 13) (y := 58)
    (by rw [prefix_eval_eq]; decide +kernel)
    (by rw [total_eval]; decide +kernel) (by rw [total_eval]; decide +kernel)
    (by rw [others_eval]; decide +kernel) (by rw [others_eval]; decide +kernel)
    (by rw [total_eval, others_eval]; decide +kernel)

private theorem remainder_at_19 : remainderValue (primes (19 : ℕ)) = 3 :=
  remainder_at_data (p := 19) (a := 11) (b := 14) (y := 77)
    (by rw [prefix_eval_eq]; decide +kernel)
    (by rw [total_eval]; decide +kernel) (by rw [total_eval]; decide +kernel)
    (by rw [others_eval]; decide +kernel) (by rw [others_eval]; decide +kernel)
    (by rw [total_eval, others_eval]; decide +kernel)

private theorem remainder_at_23 : remainderValue (primes (23 : ℕ)) = 18 :=
  remainder_at_data (p := 23) (a := 13) (b := 17) (y := 100)
    (by rw [prefix_eval_eq]; decide +kernel)
    (by rw [total_eval]; decide +kernel) (by rw [total_eval]; decide +kernel)
    (by rw [others_eval]; decide +kernel) (by rw [others_eval]; decide +kernel)
    (by rw [total_eval, others_eval]; decide +kernel)

private theorem remainder_at_29 : remainderValue (primes (29 : ℕ)) = 11 :=
  remainder_at_data (p := 29) (a := 15) (b := 19) (y := 129)
    (by rw [prefix_eval_eq]; decide +kernel)
    (by rw [total_eval]; decide +kernel) (by rw [total_eval]; decide +kernel)
    (by rw [others_eval]; decide +kernel) (by rw [others_eval]; decide +kernel)
    (by rw [total_eval, others_eval]; decide +kernel)

private theorem remainder_at_31 : remainderValue (primes (31 : ℕ)) = 27 :=
  remainder_at_data (p := 31) (a := 17) (b := 21) (y := 160)
    (by rw [prefix_eval_eq]; decide +kernel)
    (by rw [total_eval]; decide +kernel) (by rw [total_eval]; decide +kernel)
    (by rw [others_eval]; decide +kernel) (by rw [others_eval]; decide +kernel)
    (by rw [total_eval, others_eval]; decide +kernel)

private theorem remainder_at_37 : remainderValue (primes (37 : ℕ)) = 16 :=
  remainder_at_data (p := 37) (a := 19) (b := 23) (y := 197)
    (by rw [prefix_eval_eq]; decide +kernel)
    (by rw [total_eval]; decide +kernel) (by rw [total_eval]; decide +kernel)
    (by rw [others_eval]; decide +kernel) (by rw [others_eval]; decide +kernel)
    (by rw [total_eval, others_eval]; decide +kernel)

private theorem remainder_at_41 : remainderValue (primes (41 : ℕ)) = 28 :=
  remainder_at_data (p := 41) (a := 21) (b := 25) (y := 238)
    (by rw [prefix_eval_eq]; decide +kernel)
    (by rw [total_eval]; decide +kernel) (by rw [total_eval]; decide +kernel)
    (by rw [others_eval]; decide +kernel) (by rw [others_eval]; decide +kernel)
    (by rw [total_eval, others_eval]; decide +kernel)

private theorem remainder_at_43 : remainderValue (primes (43 : ℕ)) = 44 :=
  remainder_at_data (p := 43) (a := 23) (b := 27) (y := 281)
    (by rw [prefix_eval_eq]; decide +kernel)
    (by rw [total_eval]; decide +kernel) (by rw [total_eval]; decide +kernel)
    (by rw [others_eval]; decide +kernel) (by rw [others_eval]; decide +kernel)
    (by rw [total_eval, others_eval]; decide +kernel)

private theorem remainder_at_47 : remainderValue (primes (47 : ℕ)) = 31 :=
  remainder_at_data (p := 47) (a := 25) (b := 29) (y := 328)
    (by rw [prefix_eval_eq]; decide +kernel)
    (by rw [total_eval]; decide +kernel) (by rw [total_eval]; decide +kernel)
    (by rw [others_eval]; decide +kernel) (by rw [others_eval]; decide +kernel)
    (by rw [total_eval, others_eval]; decide +kernel)

private theorem remainder_at_53 : remainderValue (primes (53 : ℕ)) = 45 :=
  remainder_at_data (p := 53) (a := 27) (b := 32) (y := 381)
    (by rw [prefix_eval_eq]; decide +kernel)
    (by rw [total_eval]; decide +kernel) (by rw [total_eval]; decide +kernel)
    (by rw [others_eval]; decide +kernel) (by rw [others_eval]; decide +kernel)
    (by rw [total_eval, others_eval]; decide +kernel)

private theorem remainder_at_59 : remainderValue (primes (59 : ℕ)) = 55 :=
  remainder_at_data (p := 59) (a := 29) (b := 34) (y := 440)
    (by rw [prefix_eval_eq]; decide +kernel)
    (by rw [total_eval]; decide +kernel) (by rw [total_eval]; decide +kernel)
    (by rw [others_eval]; decide +kernel) (by rw [others_eval]; decide +kernel)
    (by rw [total_eval, others_eval]; decide +kernel)

private theorem remainder_at_61 : remainderValue (primes (61 : ℕ)) = 32 :=
  remainder_at_data (p := 61) (a := 31) (b := 35) (y := 501)
    (by rw [prefix_eval_eq]; decide +kernel)
    (by rw [total_eval]; decide +kernel) (by rw [total_eval]; decide +kernel)
    (by rw [others_eval]; decide +kernel) (by rw [others_eval]; decide +kernel)
    (by rw [total_eval, others_eval]; decide +kernel)

private theorem remainder_at_67 : remainderValue (primes (67 : ℕ)) = 42 :=
  remainder_at_data (p := 67) (a := 33) (b := 38) (y := 568)
    (by rw [prefix_eval_eq]; decide +kernel)
    (by rw [total_eval]; decide +kernel) (by rw [total_eval]; decide +kernel)
    (by rw [others_eval]; decide +kernel) (by rw [others_eval]; decide +kernel)
    (by rw [total_eval, others_eval]; decide +kernel)

private theorem remainder_at_71 : remainderValue (primes (71 : ℕ)) = 53 :=
  remainder_at_data (p := 71) (a := 35) (b := 41) (y := 639)
    (by rw [prefix_eval_eq]; decide +kernel)
    (by rw [total_eval]; decide +kernel) (by rw [total_eval]; decide +kernel)
    (by rw [others_eval]; decide +kernel) (by rw [others_eval]; decide +kernel)
    (by rw [total_eval, others_eval]; decide +kernel)

private theorem remainder_at_73 : remainderValue (primes (73 : ℕ)) = 71 :=
  remainder_at_data (p := 73) (a := 37) (b := 44) (y := 712)
    (by rw [prefix_eval_eq]; decide +kernel)
    (by rw [total_eval]; decide +kernel) (by rw [total_eval]; decide +kernel)
    (by rw [others_eval]; decide +kernel) (by rw [others_eval]; decide +kernel)
    (by rw [total_eval, others_eval]; decide +kernel)

private theorem remainder_at_79 : remainderValue (primes (79 : ℕ)) = 38 :=
  remainder_at_data (p := 79) (a := 39) (b := 45) (y := 791)
    (by rw [prefix_eval_eq]; decide +kernel)
    (by rw [total_eval]; decide +kernel) (by rw [total_eval]; decide +kernel)
    (by rw [others_eval]; decide +kernel) (by rw [others_eval]; decide +kernel)
    (by rw [total_eval, others_eval]; decide +kernel)

private theorem remainder_at_83 : remainderValue (primes (83 : ℕ)) = 52 :=
  remainder_at_data (p := 83) (a := 41) (b := 48) (y := 874)
    (by rw [prefix_eval_eq]; decide +kernel)
    (by rw [total_eval]; decide +kernel) (by rw [total_eval]; decide +kernel)
    (by rw [others_eval]; decide +kernel) (by rw [others_eval]; decide +kernel)
    (by rw [total_eval, others_eval]; decide +kernel)

private theorem remainder_at_89 : remainderValue (primes (89 : ℕ)) = 62 :=
  remainder_at_data (p := 89) (a := 43) (b := 50) (y := 963)
    (by rw [prefix_eval_eq]; decide +kernel)
    (by rw [total_eval]; decide +kernel) (by rw [total_eval]; decide +kernel)
    (by rw [others_eval]; decide +kernel) (by rw [others_eval]; decide +kernel)
    (by rw [total_eval, others_eval]; decide +kernel)

private theorem remainder_at_97 : remainderValue (primes (97 : ℕ)) = 65 :=
  remainder_at_data (p := 97) (a := 45) (b := 53) (y := 1060)
    (by rw [prefix_eval_eq]; decide +kernel)
    (by rw [total_eval]; decide +kernel) (by rw [total_eval]; decide +kernel)
    (by rw [others_eval]; decide +kernel) (by rw [others_eval]; decide +kernel)
    (by rw [total_eval, others_eval]; decide +kernel)

private theorem remainder_at_101 : remainderValue (primes (101 : ℕ)) = 69 :=
  remainder_at_data (p := 101) (a := 47) (b := 55) (y := 1161)
    (by rw [prefix_eval_eq]; decide +kernel)
    (by rw [total_eval]; decide +kernel) (by rw [total_eval]; decide +kernel)
    (by rw [others_eval]; decide +kernel) (by rw [others_eval]; decide +kernel)
    (by rw [total_eval, others_eval]; decide +kernel)

private theorem remainder_at_103 : remainderValue (primes (103 : ℕ)) = 19 :=
  remainder_at_data (p := 103) (a := 49) (b := 56) (y := 1264)
    (by rw [prefix_eval_eq]; decide +kernel)
    (by rw [total_eval]; decide +kernel) (by rw [total_eval]; decide +kernel)
    (by rw [others_eval]; decide +kernel) (by rw [others_eval]; decide +kernel)
    (by rw [total_eval, others_eval]; decide +kernel)

private theorem remainder_at_107 : remainderValue (primes (107 : ℕ)) = 26 :=
  remainder_at_data (p := 107) (a := 51) (b := 59) (y := 1371)
    (by rw [prefix_eval_eq]; decide +kernel)
    (by rw [total_eval]; decide +kernel) (by rw [total_eval]; decide +kernel)
    (by rw [others_eval]; decide +kernel) (by rw [others_eval]; decide +kernel)
    (by rw [total_eval, others_eval]; decide +kernel)

private theorem remainder_at_109 : remainderValue (primes (109 : ℕ)) = 40 :=
  remainder_at_data (p := 109) (a := 53) (b := 62) (y := 1480)
    (by rw [prefix_eval_eq]; decide +kernel)
    (by rw [total_eval]; decide +kernel) (by rw [total_eval]; decide +kernel)
    (by rw [others_eval]; decide +kernel) (by rw [others_eval]; decide +kernel)
    (by rw [total_eval, others_eval]; decide +kernel)

private theorem remainder_at_113 : remainderValue (primes (113 : ℕ)) = 54 :=
  remainder_at_data (p := 113) (a := 55) (b := 64) (y := 1593)
    (by rw [prefix_eval_eq]; decide +kernel)
    (by rw [total_eval]; decide +kernel) (by rw [total_eval]; decide +kernel)
    (by rw [others_eval]; decide +kernel) (by rw [others_eval]; decide +kernel)
    (by rw [total_eval, others_eval]; decide +kernel)

private theorem remainder_at_127 : remainderValue (primes (127 : ℕ)) = 108 :=
  remainder_at_data (p := 127) (a := 58) (b := 67) (y := 1720)
    (by rw [prefix_eval_eq]; decide +kernel)
    (by rw [total_eval]; decide +kernel) (by rw [total_eval]; decide +kernel)
    (by rw [others_eval]; decide +kernel) (by rw [others_eval]; decide +kernel)
    (by rw [total_eval, others_eval]; decide +kernel)

private theorem remainder_at_131 : remainderValue (primes (131 : ℕ)) = 106 :=
  remainder_at_data (p := 131) (a := 60) (b := 69) (y := 1851)
    (by rw [prefix_eval_eq]; decide +kernel)
    (by rw [total_eval]; decide +kernel) (by rw [total_eval]; decide +kernel)
    (by rw [others_eval]; decide +kernel) (by rw [others_eval]; decide +kernel)
    (by rw [total_eval, others_eval]; decide +kernel)

private theorem remainder_at_137 : remainderValue (primes (137 : ℕ)) = 29 :=
  remainder_at_data (p := 137) (a := 62) (b := 71) (y := 1988)
    (by rw [prefix_eval_eq]; decide +kernel)
    (by rw [total_eval]; decide +kernel) (by rw [total_eval]; decide +kernel)
    (by rw [others_eval]; decide +kernel) (by rw [others_eval]; decide +kernel)
    (by rw [total_eval, others_eval]; decide +kernel)

private theorem remainder_at_139 : remainderValue (primes (139 : ℕ)) = 29 :=
  remainder_at_data (p := 139) (a := 64) (b := 74) (y := 2127)
    (by rw [prefix_eval_eq]; decide +kernel)
    (by rw [total_eval]; decide +kernel) (by rw [total_eval]; decide +kernel)
    (by rw [others_eval]; decide +kernel) (by rw [others_eval]; decide +kernel)
    (by rw [total_eval, others_eval]; decide +kernel)

private theorem prime_list_140 : ∀ n : Fin 141, n.val.Prime → n.val ∈
    [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37,
     41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
     97, 101, 103, 107, 109, 113, 127, 131, 137, 139] := by
  decide +kernel

private theorem remainder_through_140 (p : ℕ) (pp : p.Prime) (upper : p ≤ 140) :
    (p : ℤ) ∣ remainderValue (primes (p : ℤ)) ↔ p = 2 ∨ p = 11 ∨ p = 13 := by
  have mem := prime_list_140 ⟨p, by omega⟩ pp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [remainder_at_2]
    decide +kernel
  · rw [remainder_at_3]
    decide +kernel
  · rw [remainder_at_5]
    decide +kernel
  · rw [remainder_at_7]
    decide +kernel
  · rw [remainder_at_11]
    decide +kernel
  · rw [remainder_at_13]
    decide +kernel
  · rw [remainder_at_17]
    decide +kernel
  · rw [remainder_at_19]
    decide +kernel
  · rw [remainder_at_23]
    decide +kernel
  · rw [remainder_at_29]
    decide +kernel
  · rw [remainder_at_31]
    decide +kernel
  · rw [remainder_at_37]
    decide +kernel
  · rw [remainder_at_41]
    decide +kernel
  · rw [remainder_at_43]
    decide +kernel
  · rw [remainder_at_47]
    decide +kernel
  · rw [remainder_at_53]
    decide +kernel
  · rw [remainder_at_59]
    decide +kernel
  · rw [remainder_at_61]
    decide +kernel
  · rw [remainder_at_67]
    decide +kernel
  · rw [remainder_at_71]
    decide +kernel
  · rw [remainder_at_73]
    decide +kernel
  · rw [remainder_at_79]
    decide +kernel
  · rw [remainder_at_83]
    decide +kernel
  · rw [remainder_at_89]
    decide +kernel
  · rw [remainder_at_97]
    decide +kernel
  · rw [remainder_at_101]
    decide +kernel
  · rw [remainder_at_103]
    decide +kernel
  · rw [remainder_at_107]
    decide +kernel
  · rw [remainder_at_109]
    decide +kernel
  · rw [remainder_at_113]
    decide +kernel
  · rw [remainder_at_127]
    decide +kernel
  · rw [remainder_at_131]
    decide +kernel
  · rw [remainder_at_137]
    decide +kernel
  · rw [remainder_at_139]
    decide +kernel

private theorem prefix_2000 : primes (2000 : ℕ) = 277050 := by
  rw [prefix_eval_eq]
  decide +kernel

-- Each line verifies both upper sums at the right endpoint of its interval.
private theorem span_141_to_2000 (p : ℕ) (low : 141 ≤ p) (high : p ≤ 2000) :
    triangleEnd (primes (p : ℤ)) + endpoint (primes (p : ℤ)) ≤ p := by
  by_cases h148 : p ≤ 148
  · exact span_from_interval (a := 65) (b := 75) (value := 2127) h148 (by omega)
      (by rw [prefix_eval_eq]; decide +kernel)
      (by rw [total_eval]; decide +kernel) (by rw [others_eval]; decide +kernel)
  by_cases h150 : p ≤ 150
  · exact span_from_interval (a := 67) (b := 77) (value := 2276) h150 (by omega)
      (by rw [prefix_eval_eq]; decide +kernel)
      (by rw [total_eval]; decide +kernel) (by rw [others_eval]; decide +kernel)
  by_cases h156 : p ≤ 156
  · exact span_from_interval (a := 70) (b := 80) (value := 2427) h156 (by omega)
      (by rw [prefix_eval_eq]; decide +kernel)
      (by rw [total_eval]; decide +kernel) (by rw [others_eval]; decide +kernel)
  by_cases h162 : p ≤ 162
  · exact span_from_interval (a := 72) (b := 82) (value := 2584) h162 (by omega)
      (by rw [prefix_eval_eq]; decide +kernel)
      (by rw [total_eval]; decide +kernel) (by rw [others_eval]; decide +kernel)
  by_cases h172 : p ≤ 172
  · exact span_from_interval (a := 76) (b := 87) (value := 2914) h172 (by omega)
      (by rw [prefix_eval_eq]; decide +kernel)
      (by rw [total_eval]; decide +kernel) (by rw [others_eval]; decide +kernel)
  by_cases h180 : p ≤ 180
  · exact span_from_interval (a := 81) (b := 92) (value := 3266) h180 (by omega)
      (by rw [prefix_eval_eq]; decide +kernel)
      (by rw [total_eval]; decide +kernel) (by rw [others_eval]; decide +kernel)
  by_cases h192 : p ≤ 192
  · exact span_from_interval (a := 85) (b := 96) (value := 3638) h192 (by omega)
      (by rw [prefix_eval_eq]; decide +kernel)
      (by rw [total_eval]; decide +kernel) (by rw [others_eval]; decide +kernel)
  by_cases h198 : p ≤ 198
  · exact span_from_interval (a := 90) (b := 102) (value := 4028) h198 (by omega)
      (by rw [prefix_eval_eq]; decide +kernel)
      (by rw [total_eval]; decide +kernel) (by rw [others_eval]; decide +kernel)
  by_cases h210 : p ≤ 210
  · exact span_from_interval (a := 92) (b := 105) (value := 4227) h210 (by omega)
      (by rw [prefix_eval_eq]; decide +kernel)
      (by rw [total_eval]; decide +kernel) (by rw [others_eval]; decide +kernel)
  by_cases h226 : p ≤ 226
  · exact span_from_interval (a := 97) (b := 111) (value := 4661) h226 (by omega)
      (by rw [prefix_eval_eq]; decide +kernel)
      (by rw [total_eval]; decide +kernel) (by rw [others_eval]; decide +kernel)
  by_cases h240 : p ≤ 240
  · exact span_from_interval (a := 106) (b := 120) (value := 5589) h240 (by omega)
      (by rw [prefix_eval_eq]; decide +kernel)
      (by rw [total_eval]; decide +kernel) (by rw [others_eval]; decide +kernel)
  by_cases h262 : p ≤ 262
  · exact span_from_interval (a := 113) (b := 126) (value := 6338) h262 (by omega)
      (by rw [prefix_eval_eq]; decide +kernel)
      (by rw [total_eval]; decide +kernel) (by rw [others_eval]; decide +kernel)
  by_cases h280 : p ≤ 280
  · exact span_from_interval (a := 122) (b := 136) (value := 7418) h280 (by omega)
      (by rw [prefix_eval_eq]; decide +kernel)
      (by rw [total_eval]; decide +kernel) (by rw [others_eval]; decide +kernel)
  by_cases h312 : p ≤ 312
  · exact span_from_interval (a := 133) (b := 148) (value := 8893) h312 (by omega)
      (by rw [prefix_eval_eq]; decide +kernel)
      (by rw [total_eval]; decide +kernel) (by rw [others_eval]; decide +kernel)
  by_cases h352 : p ≤ 352
  · exact span_from_interval (a := 148) (b := 165) (value := 10887) h352 (by omega)
      (by rw [prefix_eval_eq]; decide +kernel)
      (by rw [total_eval]; decide +kernel) (by rw [others_eval]; decide +kernel)
  by_cases h400 : p ≤ 400
  · exact span_from_interval (a := 167) (b := 186) (value := 13887) h400 (by omega)
      (by rw [prefix_eval_eq]; decide +kernel)
      (by rw [total_eval]; decide +kernel) (by rw [others_eval]; decide +kernel)
  by_cases h456 : p ≤ 456
  · exact span_from_interval (a := 188) (b := 210) (value := 17732) h456 (by omega)
      (by rw [prefix_eval_eq]; decide +kernel)
      (by rw [total_eval]; decide +kernel) (by rw [others_eval]; decide +kernel)
  by_cases h522 : p ≤ 522
  · exact span_from_interval (a := 215) (b := 238) (value := 23069) h522 (by omega)
      (by rw [prefix_eval_eq]; decide +kernel)
      (by rw [total_eval]; decide +kernel) (by rw [others_eval]; decide +kernel)
  by_cases h612 : p ≤ 612
  · exact span_from_interval (a := 247) (b := 274) (value := 30504) h612 (by omega)
      (by rw [prefix_eval_eq]; decide +kernel)
      (by rw [total_eval]; decide +kernel) (by rw [others_eval]; decide +kernel)
  by_cases h732 : p ≤ 732
  · exact span_from_interval (a := 291) (b := 322) (value := 42468) h732 (by omega)
      (by rw [prefix_eval_eq]; decide +kernel)
      (by rw [total_eval]; decide +kernel) (by rw [others_eval]; decide +kernel)
  by_cases h880 : p ≤ 880
  · exact span_from_interval (a := 347) (b := 382) (value := 60146) h880 (by omega)
      (by rw [prefix_eval_eq]; decide +kernel)
      (by rw [total_eval]; decide +kernel) (by rw [others_eval]; decide +kernel)
  by_cases h1068 : p ≤ 1068
  · exact span_from_interval (a := 418) (b := 460) (value := 87516) h1068 (by omega)
      (by rw [prefix_eval_eq]; decide +kernel)
      (by rw [total_eval]; decide +kernel) (by rw [others_eval]; decide +kernel)
  by_cases h1318 : p ≤ 1318
  · exact span_from_interval (a := 509) (b := 555) (value := 129419) h1318 (by omega)
      (by rw [prefix_eval_eq]; decide +kernel)
      (by rw [total_eval]; decide +kernel) (by rw [others_eval]; decide +kernel)
  by_cases h1662 : p ≤ 1662
  · exact span_from_interval (a := 630) (b := 689) (value := 198297) h1662 (by omega)
      (by rw [prefix_eval_eq]; decide +kernel)
      (by rw [total_eval]; decide +kernel) (by rw [others_eval]; decide +kernel)
  exact span_from_interval (a := 744) (b := 810)  high (by omega) prefix_2000
    (by rw [total_eval]; decide +kernel) (by rw [others_eval]; decide +kernel)

private theorem remainder_141_to_2000 (p : ℕ) (pp : p.Prime)
    (low : 141 ≤ p) (high : p ≤ 2000) : ¬(p : ℤ) ∣ remainderValue (primes (p : ℤ)) := by
  intro div
  have base : (28 : ℤ) < primes (141 : ℕ) := by rw [prefix_eval_eq]; decide +kernel
  have prefix_lower : primes (141 : ℕ) ≤ primes (p : ℤ) := prefix_mono low
  have low_value : (28 : ℤ) < primes (p : ℤ) := base.trans_le prefix_lower
  have positive : 0 < primes (p : ℤ) := lt_trans (by decide) low_value
  obtain ⟨⟨t, ht⟩, nonprime⟩ :=
    (remainder_zero_iff positive (span_141_to_2000 p low high)).mp div
  obtain ⟨b, composite, hb⟩ := nonprime_representation positive nonprime
  have hit : primes (p : ℤ) ∈ integerSums ∩ nonprimeSums ∩ primeSums :=
    ⟨⟨⟨(t : ℤ), ht⟩, ⟨(b : ℤ), by simpa using composite, hb.symm⟩⟩,
      ⟨(p : ℤ), by simpa using pp, rfl⟩⟩
  have upper := prefix_mono high
  change primes (p : ℤ) ≤ primes (2000 : ℕ) at upper
  rw [prefix_2000] at upper
  have eq := certified_closed_range (primes (p : ℤ)) hit (by omega)
  exact (ne_of_gt low_value) eq

/-- Exact terminal divisibility for all prime endpoints up to 2000. -/
theorem remainder_dvd_iff_le_2000 (p : ℕ) (pp : p.Prime) (upper : p ≤ 2000) :
    (p : ℤ) ∣ remainderValue (primes (p : ℤ)) ↔ p = 2 ∨ p = 11 ∨ p = 13 := by
  by_cases small : p ≤ 140
  · exact remainder_through_140 p pp small
  constructor
  · intro div
    exact (remainder_141_to_2000 p pp (by omega) upper div).elim
  · intro exceptional
    omega

end OMA.S_mo_212985.TerminalRemainder

#print axioms OMA.S_mo_212985.TerminalRemainder.remainder_dvd_iff_le_2000
