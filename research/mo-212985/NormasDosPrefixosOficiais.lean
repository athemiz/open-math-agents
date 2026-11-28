import DoisQuadradosPorPrimo
import NormasDoIntervaloPrimo

namespace OMA.S_mo_212985.OfficialIntervalNorms

open Progress TwoSquareTest IntervalNorms

/-- Any official coincidence forces the gcd of its two offsets to be the
square of the gcd of its two odd triangular centers. -/
theorem prefix_norm_gcd {t B p : ℕ}
    (triangular_hit : total (t : ℤ) = primes (p : ℤ))
    (nonprime_hit : others (B : ℤ) = primes (p : ℤ)) :
    Int.gcd (8 * (primes (p : ℤ) - primes (B : ℤ)) + 1)
      (8 * (primes (p : ℤ) + 2 * primes (B : ℤ)) + 1) =
      (Int.gcd (2 * (t : ℤ) + 1) (2 * (B : ℤ) + 1)) ^ 2 := by
  have first : (2 * (t : ℤ) + 1) ^ 2 = 8 * primes (p : ℤ) + 1 := by
    nlinarith only [twice_total t, triangular_hit]
  have second : (2 * (B : ℤ) + 1) ^ 2 =
      8 * (primes (p : ℤ) + primes (B : ℤ)) + 1 := by
    nlinarith only [twice_total B, partition (B : ℤ), nonprime_hit]
  obtain ⟨lower, upper⟩ := interval_norm_identities first second
  rw [lower, upper]
  exact gcd_norms _ _

private theorem others_mono : Monotone (fun b : ℕ => others (b : ℤ)) := by
  intro a b order
  unfold others
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro z hz
    obtain ⟨mem, composite⟩ := Finset.mem_filter.mp hz
    obtain ⟨lower, upper⟩ := Finset.mem_Icc.mp mem
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨lower, by omega⟩, composite⟩
  · intro z hz _
    have lower := (Finset.mem_Icc.mp (Finset.mem_filter.mp hz).1).1
    omega

private theorem endpoint_from_bracket {a : ℕ} {Y : ℤ}
    (lower : others (a : ℤ) < Y) (upper : Y ≤ others ((a + 1 : ℕ) : ℤ)) :
    endpoint Y = a + 1 := by
  unfold endpoint
  refine (Nat.find_eq_iff _).mpr ⟨upper, fun i hi => ?_⟩
  have bound := others_mono (Nat.le_of_lt_succ hi)
  exact not_le_of_gt (bound.trans_lt lower)

private theorem prime_sum_59 : primes (59 : ℤ) = 440 := by decide

private theorem prime_sum_35 : primes ((35 : ℕ) : ℤ) = 160 := by decide

private theorem prime_sum_34 : primes (34 : ℤ) = 160 := by decide

/-- The canonical cutoff for the actual prime prefix through 59 is 35. -/
theorem endpoint_of_prime_59 : endpoint (primes (59 : ℤ)) = 35 := by
  rw [prime_sum_59]
  exact endpoint_from_bracket (a := 34) (by decide) (by decide)

/-- The official pair of square tests at 59 would make 9 divide its
upper norm, although the official sums make that norm exactly 6081. -/
theorem reject_prime_59_by_norm :
    ¬ (squareTest (primes (59 : ℤ)) ∧
      squareTest (primes (59 : ℤ) + primes (endpoint (primes (59 : ℤ)) : ℤ))) := by
  rintro ⟨⟨x, first⟩, ⟨y, second⟩⟩
  have high := (interval_norm_identities first second).2
  rw [endpoint_of_prime_59, prime_sum_59, prime_sum_35] at high
  have divides : (3 : ℤ) ∣ upperNorm (x : ℤ) (y : ℤ) := by
    rw [← high]
    decide
  have square := inert_sq_dvd_upperNorm (by decide : Nat.Prime 3)
    (by decide : ¬ ∃ r : ZMod 3, r ^ 2 = 2) divides
  rw [← high] at square
  exact (by decide : ¬ (3 : ℤ) ^ 2 ∣ 8 * (440 + 2 * 160) + 1) square

/-- No triangular and nonprime prefixes give the official prime prefix
through 59, with any choice of their endpoints. -/
theorem no_official_hit_59 {t B : ℕ}
    (triangular_hit : total (t : ℤ) = primes (59 : ℤ))
    (nonprime_hit : others (B : ℤ) = primes (59 : ℤ)) : False := by
  have reaches : primes (59 : ℤ) ≤ others (endpoint (primes (59 : ℤ)) : ℤ) := by
    unfold endpoint
    exact Nat.find_spec (p := fun b : ℕ => primes (59 : ℤ) ≤ others (b : ℤ)) _
  have le_B : endpoint (primes (59 : ℤ)) ≤ B := by
    unfold endpoint
    exact Nat.find_min' _ nonprime_hit.ge
  have canonical_hit := le_antisymm ((others_mono le_B).trans nonprime_hit.le) reaches
  have positive : 0 < primes (59 : ℤ) := by rw [prime_sum_59]; decide
  refine reject_prime_59_by_norm
    ⟨⟨2 * t + 1, ?_⟩, (second_square positive).mpr canonical_hit⟩
  push_cast
  nlinarith only [twice_total t, triangular_hit]

/-- At an integer crossing, a factor of the triangular index product
must see the prime interval discriminant as a square in a triple hit. -/
theorem index_square_necessity {q t B p : ℕ}
    (crossing : others (B : ℤ) = total (t : ℤ))
    (hit : primes (p : ℤ) = total (t : ℤ))
    (factor : (q : ℤ) ∣ (t : ℤ) * ((t : ℤ) + 1)) :
    ∃ r : ZMod q, r ^ 2 = ((1 - 8 * (primes (p : ℤ) - primes (B : ℤ)) : ℤ) : ZMod q) := by
  have eq : 1 - 8 * (primes (p : ℤ) - primes (B : ℤ)) =
      (2 * (B : ℤ) + 1) ^ 2 - 8 * ((t : ℤ) * ((t : ℤ) + 1)) := by
    nlinarith only [crossing, hit, partition (B : ℤ), twice_total B, twice_total t]
  have removed : ((8 * ((t : ℤ) * ((t : ℤ) + 1)) : ℤ) : ZMod q) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr (dvd_mul_of_dvd_right factor 8)
  refine ⟨((2 * (B : ℤ) + 1 : ℤ) : ZMod q), ?_⟩
  have cast_eq := congrArg (fun v : ℤ => (v : ZMod q)) eq
  simpa only [Int.cast_sub, Int.cast_pow, removed, sub_zero] using cast_eq.symm

/-- The crossing 435 is attained at T(29) and C(34), strictly between
the prime prefixes at 58 and 59. Its own cutoff is 34. -/
theorem crossing_435_data :
    total (29 : ℤ) = 435 ∧ others (34 : ℤ) = 435 ∧ endpoint (435 : ℤ) = 34 ∧
      primes (58 : ℤ) = 381 ∧ primes (59 : ℤ) = 440 := by
  refine ⟨by decide, by decide, ?_, by decide, prime_sum_59⟩
  exact endpoint_from_bracket (a := 33) (by decide) (by decide)

theorem crossing_435_block_residue :
    ((1 - 8 * (primes (59 : ℤ) - primes (34 : ℤ)) : ℤ) : ZMod 3) = 2 := by
  rw [prime_sum_59, prime_sum_34]
  decide

/-- The prime interval from 34 to 59 supplies the nonresidue 2 modulo 3. -/
theorem crossing_435_witness :
    ¬ ∃ r : ZMod 3, r ^ 2 =
      ((1 - 8 * (primes (59 : ℤ) - primes (34 : ℤ)) : ℤ) : ZMod 3) := by
  rw [crossing_435_block_residue]
  decide

theorem crossing_435_rejects_prime_59 : primes (59 : ℤ) ≠ 435 := by
  intro hit
  have cross : others (34 : ℤ) = total (29 : ℤ) :=
    crossing_435_data.2.1.trans crossing_435_data.1.symm
  have exact_hit : primes (59 : ℤ) = total (29 : ℤ) :=
    hit.trans crossing_435_data.1.symm
  exact crossing_435_witness
    (index_square_necessity (t := 29) (B := 34) (p := 59) cross exact_hit (by decide))

#print axioms prefix_norm_gcd
#print axioms endpoint_of_prime_59
#print axioms reject_prime_59_by_norm
#print axioms no_official_hit_59
#print axioms index_square_necessity
#print axioms crossing_435_rejects_prime_59

end OMA.S_mo_212985.OfficialIntervalNorms
