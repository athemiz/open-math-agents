import PotenciasPrimasNaJanela
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.ModEq

namespace OMA.S_mo_212985.UpperRankWindow

open Progress
open scoped BigOperators

def tail (A x : ℕ) : Finset ℕ := x.primesLE \ A.primesLE

theorem mem_tail {A x q : ℕ} : q ∈ tail A x ↔ A < q ∧ q ≤ x ∧ q.Prime := by
  simp only [tail, Finset.mem_sdiff, Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨qx, hp⟩, before⟩
    exact ⟨lt_of_not_ge (fun h => before ⟨h, hp⟩), qx, hp⟩
  · rintro ⟨above, qx, hp⟩
    exact ⟨⟨qx, hp⟩, fun h => above.not_ge h.1⟩

/-- The wheel counts admissible positions; it uses no primality decisions in the window. -/
theorem tail_card_le_wheel {A x M cycles : ℕ} (Mpos : 0 < M) (MA : M ≤ A)
    (xmax : x < A + cycles * M) : (tail A x).card ≤ cycles * M.totient := by
  let residues := (Finset.range M).filter (fun r => M.Coprime r)
  let holes := (Finset.range cycles).product residues
  let place := fun q : ℕ => ((q - A) / M, q % M)
  have size : holes.card = cycles * M.totient := by
    simp [holes, residues, Nat.totient_eq_card_coprime]
  rw [← size]
  apply Finset.card_le_card_of_injOn place
  · intro q hq
    obtain ⟨above, qx, prime⟩ := mem_tail.mp hq
    have off : q - A < cycles * M := by omega
    have cop : q.Coprime M := prime.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt Mpos (MA.trans_lt above))
    have remCop : (q % M).Coprime M := (Nat.coprime_add_mul_left_left (q % M) M (q / M)).mp
      (by rwa [Nat.mod_add_div])
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul Mpos).mpr off),
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt q Mpos), remCop.symm⟩⟩
  · intro q hq s hs equal
    have first := congrArg Prod.fst equal
    change (q - A) / M = (s - A) / M at first
    have congruence : q ≡ s [MOD M] := congrArg Prod.snd equal
    have qA := (mem_tail.mp hq).1.le
    have sA := (mem_tail.mp hs).1.le
    have second := Nat.ModEq.sub qA sA congruence (Nat.ModEq.refl A)
    change (q - A) % M = (s - A) % M at second
    have qsum := Nat.mod_add_div (q - A) M
    have ssum := Nat.mod_add_div (s - A) M
    rw [first, second] at qsum
    omega

theorem tail_sum {A x : ℕ} (Ax : A ≤ x) :
    primes (x : ℤ) = primes (A : ℤ) + ∑ q ∈ tail A x, (q : ℤ) := by
  have subset : A.primesLE ⊆ x.primesLE := by
    intro q hq
    obtain ⟨le, prime⟩ := Nat.mem_primesLE.mp hq
    exact Nat.mem_primesLE.mpr ⟨le.trans Ax, prime⟩
  rw [TerminalPrimePower.primes_eq_sum_primesLE, TerminalPrimePower.primes_eq_sum_primesLE]
  simpa only [tail, add_comm] using
    (Finset.sum_sdiff (f := fun q : ℕ => (q : ℤ)) subset).symm

theorem tail_envelope {A x W : ℕ} (Ax : A ≤ x) (xmax : x ≤ A + W) :
    ∃ e : ℤ, 0 ≤ e ∧ e ≤ (W : ℤ) * (tail A x).card ∧
      primes (x : ℤ) = primes (A : ℤ) + (A : ℤ) * (tail A x).card + e := by
  let block := tail A x
  have lo : (A : ℤ) * block.card ≤ ∑ q ∈ block, (q : ℤ) := by
    calc
      _ = ∑ _q ∈ block, (A : ℤ) := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum (fun q hq => by exact_mod_cast (mem_tail.mp hq).1.le)
  have hi : (∑ q ∈ block, (q : ℤ)) ≤ ((A : ℤ) + W) * block.card := by
    calc
      _ ≤ ∑ _q ∈ block, ((A : ℤ) + W) := by
        apply Finset.sum_le_sum
        intro q hq
        exact_mod_cast (mem_tail.mp hq).2.1.trans xmax
      _ = _ := by simp [mul_comm]
  refine ⟨(∑ q ∈ block, (q : ℤ)) - (A : ℤ) * block.card, sub_nonneg.mpr lo, ?_, ?_⟩
  · change _ ≤ (W : ℤ) * block.card
    linarith only [hi]
  · rw [tail_sum Ax]
    change primes (A : ℤ) + (∑ q ∈ block, (q : ℤ)) = _
    linarith

/-- Exact data placing the full rank envelope strictly between adjacent multiples of `L`. -/
structure RankCertificate (A K W L delta : ℤ) where
  num : ℤ
  den : ℤ
  height : ℤ
  bin : ℤ
  den_nonneg : 0 ≤ den
  height_bound : 2 * delta + 2 * K * (A + W) ≤ L * height
  lower : bin * L < 2 * den * delta + min 0 (K * (2 * den * A - num * L)) - den * height ^ 2
  upper : 2 * den * delta + max 0 (K * (2 * den * A - num * L)) + 2 * den * W * K <
    (bin + 1) * L

theorem exclude_quadratic {A K W L delta k e h : ℤ} (cert : RankCertificate A K W L delta)
    (Lpos : 0 < L) (Wnonneg : 0 ≤ W) (span : 0 ≤ A + W)
    (k0 : 0 ≤ k) (kmax : k ≤ K) (e0 : 0 ≤ e) (emax : e ≤ W * k) (h0 : 0 ≤ h) :
    L * h + h ^ 2 ≠ 2 * delta + 2 * A * k + 2 * e := by
  intro eq
  rcases cert with ⟨m, d, H, bin, d0, height, lower, upper⟩
  have khigh := mul_le_mul_of_nonneg_right kmax span
  have Hbound : L * h ≤ L * H := by linarith only [eq, height, khigh, emax, sq_nonneg h]
  have hH : h ≤ H := le_of_mul_le_mul_left Hbound Lpos
  have sqH : h ^ 2 ≤ H ^ 2 := by
    rw [pow_two, pow_two]
    exact mul_le_mul hH hH h0 (h0.trans hH)
  let E := 2 * d * A - m * L
  have slopeBounds : min 0 (K * E) ≤ k * E ∧ k * E ≤ max 0 (K * E) := by
    by_cases E0 : 0 ≤ E
    · have KE := mul_nonneg (k0.trans kmax) E0
      rw [min_eq_left KE, max_eq_right KE]
      exact ⟨mul_nonneg k0 E0, mul_le_mul_of_nonneg_right kmax E0⟩
    · have Eneg : E ≤ 0 := by omega
      have KE := mul_nonpos_of_nonneg_of_nonpos (k0.trans kmax) Eneg
      rw [min_eq_right KE, max_eq_left KE]
      exact ⟨mul_le_mul_of_nonpos_right kmax Eneg, mul_nonpos_of_nonneg_of_nonpos k0 Eneg⟩
  have curvature := mul_le_mul_of_nonneg_left sqH d0
  have excess0 := mul_nonneg d0 e0
  have excessHi := mul_le_mul_of_nonneg_left (emax.trans (mul_le_mul_of_nonneg_left kmax Wnonneg)) d0
  have identity : L * (d * h - m * k) = 2 * d * delta + k * E + 2 * d * e - d * h ^ 2 := by
    dsimp [E]
    linear_combination d * eq
  change bin * L < 2 * d * delta + min 0 (K * E) - d * H ^ 2 at lower
  change 2 * d * delta + max 0 (K * E) + 2 * d * W * K < (bin + 1) * L at upper
  have left : L * bin < L * (d * h - m * k) := by
    linarith only [identity, lower, slopeBounds.1, curvature, excess0]
  have right : L * (d * h - m * k) < L * (bin + 1) := by
    have curved := mul_nonneg d0 (sq_nonneg h)
    linarith only [identity, upper, slopeBounds.2, excessHi, curved]
  have a := lt_of_mul_lt_mul_left left Lpos.le
  have b := lt_of_mul_lt_mul_left right Lpos.le
  omega

/-- A single certificate excludes any triangular prime prefix in the physical window. -/
theorem no_triangle_in_window {A x M cycles K t0 : ℕ} {Y delta : ℤ}
    (Mpos : 0 < M) (MA : M ≤ A) (ranks : cycles * M.totient ≤ K)
    (t0pos : 0 < t0) (anchor : primes (A : ℤ) = Y)
    (anchor_delta : 2 * Y = (t0 : ℤ) * ((t0 : ℤ) + 1) + 2 * delta) (delta0 : 0 ≤ delta)
    (cert : RankCertificate A K (cycles * M : ℕ) (2 * (t0 : ℤ) + 1) delta)
    (Ax : A ≤ x) (xmax : x < A + cycles * M) : primes (x : ℤ) ∉ integerSums := by
  rintro ⟨t, hit⟩
  change total t = primes (x : ℤ) at hit
  let k : ℤ := (tail A x).card
  have k0 : 0 ≤ k := Int.natCast_nonneg _
  have kK : k ≤ K := by
    change ((tail A x).card : ℤ) ≤ (K : ℤ)
    exact_mod_cast (tail_card_le_wheel Mpos MA xmax).trans ranks
  obtain ⟨e, e0, emax, exactSum⟩ := tail_envelope Ax xmax.le
  change e ≤ ((cycles * M : ℕ) : ℤ) * k at emax
  change primes (x : ℤ) = primes (A : ℤ) + (A : ℤ) * k + e at exactSum
  rw [anchor] at exactSum
  have base := twice_total t0
  have Yge : total (t0 : ℤ) ≤ total t := by
    linarith only [exactSum, hit, base, anchor_delta, delta0, e0, mul_nonneg (Int.natCast_nonneg A) k0]
  have possible : 0 ≤ t := by
    by_contra! negative
    have Z : total t = 0 := by simp [total, Finset.Icc_eq_empty_of_lt (show t < 1 by omega)]
    have pos : 0 < (t0 : ℤ) * ((t0 : ℤ) + 1) := mul_pos (by exact_mod_cast t0pos) (by positivity)
    linarith only [base, Yge, Z, pos]
  have triangle := twice_total t.toNat
  rw [Int.toNat_of_nonneg possible] at triangle
  have h0 : 0 ≤ t - t0 := by
    by_contra! below
    have prod := mul_neg_of_neg_of_pos below (show 0 < t + (t0 : ℤ) + 1 by omega)
    nlinarith only [triangle, base, Yge, prod]
  have identity : (2 * (t0 : ℤ) + 1) * (t - t0) + (t - t0) ^ 2 = 2 * delta + 2 * (A : ℤ) * k + 2 * e := by
    linarith only [triangle, anchor_delta, exactSum, hit]
  exact exclude_quadratic cert (by positivity) (by positivity) (by positivity) k0 kK e0 emax h0 identity

#print axioms tail_card_le_wheel
#print axioms tail_sum
#print axioms tail_envelope
#print axioms exclude_quadratic
#print axioms no_triangle_in_window

end OMA.S_mo_212985.UpperRankWindow
