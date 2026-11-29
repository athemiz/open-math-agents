import CrivoPorBits

namespace OMA.S_mo_212985.BitSieve.Certified.SixthRows

set_option maxRecDepth 160000
set_option maxHeartbeats 0

private def trialDivisors : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]

private theorem trialDivisors_ok : trialDivisors = primesThrough 37 := by
  decide +kernel

private def trialPrime (n : ℕ) : Bool :=
  decide (2 ≤ n) && !(trialDivisors.any fun q => decide (q < n ∧ q ∣ n))

private theorem trialPrime_ok {n : ℕ} (hn : n ≤ 1439) : trialPrime n = true ↔ n.Prime := by
  constructor
  · intro h
    have hn2 : 2 ≤ n := by
      have checked := h
      simp [trialPrime] at checked
      exact checked.1
    by_contra composite
    have hprime := Nat.minFac_prime (show n ≠ 1 by omega)
    have proper := (Nat.not_prime_iff_minFac_lt hn2).mp composite
    have hsquare := Nat.minFac_sq_le_self (show 0 < n by omega) composite
    have hlimit : n.minFac ≤ 37 := by
      by_contra! hlarge
      have tooLarge := Nat.pow_le_pow_left hlarge 2
      norm_num at tooLarge
      omega
    have hmem : n.minFac ∈ trialDivisors := by
      rw [trialDivisors_ok]
      exact mem_primesThrough.mpr ⟨hprime, hlimit⟩
    have hit : (trialDivisors.any fun q => decide (q < n ∧ q ∣ n)) = true :=
      List.any_eq_true.mpr ⟨n.minFac, hmem, decide_eq_true ⟨proper, Nat.minFac_dvd n⟩⟩
    rw [trialPrime, hit] at h
    simp at h
  · intro hp
    have misses : (trialDivisors.any fun q => decide (q < n ∧ q ∣ n)) = false := by
      apply List.any_eq_false.mpr
      intro q hmem htest
      have hq := (mem_primesThrough.mp (trialDivisors_ok ▸ hmem)).1
      have ⟨hlt, hdvd⟩ := of_decide_eq_true htest
      rcases (Nat.dvd_prime hp).mp hdvd with heq | heq
      · have := hq.two_le
        omega
      · omega
    rw [trialPrime, misses]
    simp [hp.two_le]

private theorem trialTable_ok : (List.range 1440).filter trialPrime = primesThrough 1439 := by
  unfold primesThrough
  apply List.filter_congr
  intro n hmem
  have hlt := List.mem_range.mp hmem
  apply Bool.eq_iff_iff.mpr
  simp [trialPrime_ok (show n ≤ 1439 by omega)]

private def sievePrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43,
  47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107,
  109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181,
  191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263,
  269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349,
  353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433,
  439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521,
  523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613,
  617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701,
  709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809,
  811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887,
  907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997,
  1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091,
  1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193,
  1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291,
  1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423,
  1427, 1429, 1433, 1439]

private theorem sievePrimes_ok : sievePrimes = primesThrough 1439 := by
  rw [← trialTable_ok]
  decide +kernel

def rows (width : ℕ) : List (ℕ × ℕ) := rowTable width sievePrimes

theorem rows_ok (width : ℕ) : rows width = rowTable width (primesThrough 1439) :=
  congrArg (rowTable width) sievePrimes_ok

end OMA.S_mo_212985.BitSieve.Certified.SixthRows

#print axioms OMA.S_mo_212985.BitSieve.Certified.SixthRows.rows_ok
