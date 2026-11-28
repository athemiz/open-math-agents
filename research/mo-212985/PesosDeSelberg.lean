import MajoranteDosPrimos
import DiscrepanciaDaRoda

namespace OMA.S_mo_212985.TerminalBound

open scoped BigOperators

-- BEGIN GENERATED SELBERG WEIGHTS
private def table : List (ℕ × ℤ) :=
  [(1, 5), (11, -4), (13, -4), (17, -4), (19, -4), (23, -3), (29, -3), (31, -3),
   (37, -3), (41, -3), (43, -3), (47, -3), (53, -3), (59, -3), (61, -3), (67, -3),
   (71, -3), (73, -3), (79, -3), (83, -3), (89, -3), (97, -2), (101, -2), (103, -2),
   (107, -2), (109, -2), (113, -2), (127, -2), (131, -2), (137, -2), (139, -2), (143, 3),
   (149, -2), (151, -2), (157, -2), (163, -2), (167, -2), (173, -2), (179, -2), (181, -2),
   (187, 3), (191, -2), (193, -2), (197, -2), (199, -2), (209, 3), (211, -2), (221, 3),
   (223, -2), (227, -2), (229, -2), (233, -2), (239, -2), (241, -2), (247, 3), (251, -2),
   (253, 3), (257, -2), (263, -2), (269, -2), (271, -2), (277, -2), (281, -2), (283, -2),
   (293, -2), (299, 3), (307, -2), (311, -2), (313, -2), (317, -2), (319, 3), (323, 3),
   (331, -2), (337, -2), (341, 3), (347, -2), (349, -2), (353, -2), (359, -2), (367, -2),
   (373, -2), (377, 3), (379, -2), (383, -2), (389, -2), (391, 3), (397, -2), (401, -2),
   (403, 3), (407, 3), (409, -2), (419, -2), (421, -2), (431, -2), (433, -2), (437, 3),
   (439, -2), (443, -2), (449, -2), (451, 3), (457, -2), (461, -2), (463, -2), (467, -2),
   (473, 3), (479, -2), (481, 3), (487, -2), (491, -2), (493, 3), (499, -2), (503, -2),
   (509, -2), (517, 3), (521, -2), (523, -2), (527, 3), (533, 3), (541, -2), (547, -2),
   (551, 3), (557, -2), (559, 3), (563, -2), (569, -2), (571, -2), (577, -2), (583, 3),
   (587, -2), (589, 2), (593, -2), (599, -2), (601, -2), (607, -2), (611, 3), (613, -2),
   (617, -2), (619, -2), (629, 3), (631, -2), (641, -2), (643, -2), (647, -2), (649, 3),
   (653, -2), (659, -2), (661, -2), (667, 2), (671, 3), (673, -2), (677, -2), (683, -2),
   (689, 3), (691, -2), (697, 2), (701, -2), (703, 2), (709, -2), (713, 2), (719, -2),
   (727, -2), (731, 2), (733, -2), (737, 3), (739, -2), (743, -2), (751, -2), (757, -2),
   (761, -2), (767, 3), (769, -2), (773, -2), (779, 2), (781, 3), (787, -2), (793, 3),
   (797, -2), (799, 2), (803, 3), (809, -2), (811, -2), (817, 2), (821, -2), (823, -2),
   (827, -2), (829, -2), (839, -2), (851, 2), (853, -2), (857, -2), (859, -2), (863, -2),
   (869, 3), (871, 3), (877, -2), (881, -2), (883, -2), (887, -2), (893, 2), (899, 2),
   (901, 2), (907, -2), (911, -2), (913, 3), (919, -2), (923, 3), (929, -2), (937, -2),
   (941, -2), (943, 2), (947, -2), (949, 3), (953, -2), (967, -2), (971, -2), (977, -2),
   (979, 3), (983, -2), (989, 2), (991, -2), (997, -2)]
-- END GENERATED SELBERG WEIGHTS

private def support : Finset ℕ := (table.map Prod.fst).toFinset
private def weight (d : ℕ) : ℤ := (table.lookup d).getD 0

set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private theorem keys_nodup : (table.map Prod.fst).Nodup := by decide +kernel

set_option maxRecDepth 15000 in
private theorem table_valid : table.all (fun x => decide (0 < x.1 ∧ x.1 ≤ 1000 ∧ x.1.Coprime 210)) = true := by
  decide +kernel

private theorem support_valid {d : ℕ} (hd : d ∈ support) : 0 < d ∧ d ≤ 1000 ∧ d.Coprime 210 := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hd)
  exact of_decide_eq_true (List.all_eq_true.mp table_valid x hx)

private theorem lookup_pair {xs : List (ℕ × ℤ)} {p : ℕ × ℤ}
    (hs : (xs.map Prod.fst).Nodup) (hp : p ∈ xs) : xs.lookup p.1 = some p.2 := by
  induction xs with
  | nil => simp at hp
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at hs
    rcases List.mem_cons.mp hp with h | h
    · subst p
      rcases x with ⟨d, a⟩
      simp
    · have hne : p.1 ≠ x.1 := fun eq => hs.1 (eq ▸ List.mem_map_of_mem h)
      rw [List.lookup_cons, show (p.1 == x.1) = false by simp [hne]]
      exact ih hs.2 h

private theorem sum_to_list {α β : Type} [DecidableEq α] [AddCommMonoid β]
    {xs : List α} (hs : xs.Nodup) (f : α → β) :
    ∑ x ∈ xs.toFinset, f x = (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hs
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using hs.1), List.map_cons, List.sum_cons, ih hs.2]

private theorem sum_support {α : Type} [AddCommMonoid α] (f : ℕ → ℤ → α) :
    ∑ d ∈ support, f d (weight d) = (table.map fun x => f x.1 x.2).sum := by
  rw [support, sum_to_list keys_nodup, List.map_map]
  refine congrArg List.sum ?_
  apply List.map_congr_left
  intro x hx
  simp [weight, lookup_pair keys_nodup hx]

private theorem norm_exact : sieveNorm support weight = 510 := by
  rw [sieveNorm, sum_support (fun _ a => |(a : ℚ)|)]
  decide +kernel

-- Round each signed pair contribution upwards at a denominator of 10^8.
private def scaledCeil (a : ℤ) (m : ℕ) : ℤ :=
  (a * 100000000 + (m : ℤ) - 1) / (m : ℤ)

private theorem quotient_le_scaledCeil (a : ℤ) {m : ℕ} (hm : 0 < m) :
    (a : ℚ) / (m : ℚ) ≤ (scaledCeil a m : ℚ) / 100000000 := by
  have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hmQ : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
  let x : ℤ := a * 100000000 + (m : ℤ) - 1
  have hrem := Int.emod_lt_of_pos x hmZ
  have hdiv := Int.ediv_mul_add_emod x (m : ℤ)
  have hz : a * 100000000 ≤ scaledCeil a m * (m : ℤ) := by
    change a * 100000000 ≤ x / (m : ℤ) * (m : ℤ)
    have h := show x = a * 100000000 + (m : ℤ) - 1 by rfl
    omega
  exact (div_le_div_iff₀ hmQ (by norm_num)).mpr (by exact_mod_cast hz)

private def row (x : ℕ × ℤ) : ℤ :=
  (table.map (fun y => scaledCeil (x.2 * y.2) (x.1.lcm y.1))).sum

private def scaledTotal : ℤ := (table.map row).sum

set_option maxRecDepth 30000 in
set_option maxHeartbeats 30000000 in
private theorem scaled_bound : scaledTotal ≤ 1157000000 := by decide +kernel

private theorem main_bound : sieveMain support weight ≤ (1157 / 100 : ℚ) := by
  have hfinite :
      ∑ d ∈ support, ∑ e ∈ support, scaledCeil (weight d * weight e) (d.lcm e) = scaledTotal := by
    rw [scaledTotal, sum_support (fun d a => ∑ e ∈ support, scaledCeil (a * weight e) (d.lcm e))]
    refine congrArg List.sum ?_
    apply List.map_congr_left
    intro x _
    exact sum_support (fun e b => scaledCeil (x.2 * b) (x.1.lcm e))
  have hsum : sieveMain support weight ≤ (scaledTotal : ℚ) / 100000000 := by
    rw [sieveMain, ← hfinite]
    push_cast
    simp_rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro d hd
    apply Finset.sum_le_sum
    intro e he
    have hpos := Nat.lcm_pos (support_valid hd).1 (support_valid he).1
    simpa only [Int.cast_mul] using quotient_le_scaledCeil (weight d * weight e) hpos
  have hscaled : (scaledTotal : ℚ) ≤ 1157000000 := by exact_mod_cast scaled_bound
  linarith only [hsum, hscaled]

private theorem prime_sum_majorant (p : ℕ) :
    (Progress.primes (p : ℤ) : ℚ) ≤
      500500 + ((4 / 35 : ℚ) * (1157 / 100) / 25) * (p : ℚ)^2 + 20808 * (p : ℚ) := by
  have hdisc (l : ℕ) (hl : 0 < l) := wheel_discrepancy_sum p l hl
  have hSieve := prime_sum_le_weighted_sieve p 1000 support weight 5 (by decide)
    (by decide +kernel) (by decide) (by decide)
    (fun _ hd => (support_valid hd).2.1) (fun _ hd => (support_valid hd).2.2)
    (fun l hl => by simpa only [Nat.cast_sum] using hdisc l hl)
  rw [norm_exact] at hSieve
  have hmain := mul_le_mul_of_nonneg_left main_bound
    (show (0 : ℚ) ≤ (4 / 35 : ℚ) * (p : ℚ)^2 by positivity)
  nlinarith only [hSieve, hmain]

/-- A certified Selberg upper bound for the prime prefix sum above `2^23`. -/
theorem prime_sum_bound_two_pow_23 (p : ℕ) (hp : 2 ^ 23 ≤ p) :
    18 * Progress.primes (p : ℤ) ≤ (p : ℤ) ^ 2 := by
  have hpN : 8388608 ≤ p := by simpa using hp
  have hpQ : (8388608 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hpN
  have hp₀ : (0 : ℚ) ≤ p := Nat.cast_nonneg _
  have hsq := mul_le_mul hpQ hpQ (by norm_num) hp₀
  have hconstant : (500500 : ℚ) ≤ (500500 / (8388608 : ℚ)^2) * (p : ℚ)^2 := by
    nlinarith only [hsq]
  have hlinear : (20808 : ℚ) * (p : ℚ) ≤ (20808 / 8388608 : ℚ) * (p : ℚ)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hpQ hp₀]
  have hcoeff : (500500 : ℚ) / 8388608^2 + (4 / 35) * (1157 / 100) / 25 +
      20808 / 8388608 ≤ 1 / 18 := by norm_num
  have hfinal : (18 : ℚ) * (Progress.primes (p : ℤ) : ℚ) ≤ (p : ℚ)^2 := by
    nlinarith only [prime_sum_majorant p, hconstant, hlinear,
      mul_le_mul_of_nonneg_right hcoeff (sq_nonneg (p : ℚ))]
  exact_mod_cast hfinal

/-- The same weights give a bound from four million with coefficient `5/86`. -/
theorem prime_sum_bound_four_million (p : ℕ) (hp : 4000000 ≤ p) :
    86 * Progress.primes (p : ℤ) ≤ 5 * (p : ℤ) ^ 2 := by
  have hpQ : (4000000 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
  have hp₀ : (0 : ℚ) ≤ p := Nat.cast_nonneg _
  have hsq := mul_le_mul hpQ hpQ (by norm_num) hp₀
  have hconstant : (500500 : ℚ) ≤ (500500 / (4000000 : ℚ)^2) * (p : ℚ)^2 := by
    nlinarith only [hsq]
  have hlinear : (20808 : ℚ) * (p : ℚ) ≤ (20808 / 4000000 : ℚ) * (p : ℚ)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hpQ hp₀]
  have hcoeff : (500500 : ℚ) / 4000000^2 + (4 / 35) * (1157 / 100) / 25 +
      20808 / 4000000 ≤ 5 / 86 := by norm_num
  have hfinal : (86 : ℚ) * (Progress.primes (p : ℤ) : ℚ) ≤ 5 * (p : ℚ)^2 := by
    nlinarith only [prime_sum_majorant p, hconstant, hlinear,
      mul_le_mul_of_nonneg_right hcoeff (sq_nonneg (p : ℚ))]
  exact_mod_cast hfinal

end OMA.S_mo_212985.TerminalBound

#print axioms OMA.S_mo_212985.TerminalBound.prime_sum_bound_two_pow_23
#print axioms OMA.S_mo_212985.TerminalBound.prime_sum_bound_four_million
