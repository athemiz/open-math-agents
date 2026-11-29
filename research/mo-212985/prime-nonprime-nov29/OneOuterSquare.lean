import DirectionOfTwentyEight
import Mathlib.NumberTheory.PythagoreanTriples
import Mathlib.Data.Nat.PrimeFin

namespace OMA.S_mo_212985.OneOuterSquare

open Progress

private theorem odd_of_square {x k : ℤ} (h : x ^ 2 = 8 * k + 1) : x % 2 = 1 := by
  rcases Int.emod_two_eq_zero_or_one x with he | ho
  · obtain ⟨v, hv⟩ := Int.dvd_of_emod_eq_zero he
    rw [hv, mul_pow] at h
    norm_num at h
    omega
  · exact ho

/-- Three positive odd square roots in arithmetic progression give two primitive
Pythagorean parameters and the common scale. -/
theorem progression_parameters {r a s U : ℤ}
    (hr : 0 < r) (ha : 0 < a) (hrs : r < s) (hro : r % 2 = 1) (hso : s % 2 = 1)
    (hap : s ^ 2 + r ^ 2 = 2 * a ^ 2) (hd : s ^ 2 - r ^ 2 = 16 * U) :
    ∃ g m n : ℤ,
      0 < g ∧ g % 2 = 1 ∧ 0 < n ∧ n < m ∧ IsCoprime m n ∧
      m % 2 ≠ n % 2 ∧ g = (Int.gcd r s : ℤ) ∧ g = (Int.gcd a s : ℤ) ∧
      s = g * (m ^ 2 - n ^ 2 + 2 * m * n) ∧
      a = g * (m ^ 2 + n ^ 2) ∧
      2 * U = g ^ 2 * (m * n * (m - n) * (m + n)) := by
  let A := (s + r) / 2
  let L := (s - r) / 2
  have hA : 2 * A = s + r := by dsimp [A]; omega
  have hL : 2 * L = s - r := by dsimp [L]; omega
  have hApos : 0 < A := by omega
  have hLpos : 0 < L := by omega
  have htrip : PythagoreanTriple A L a := by
    change A * A + L * L = a * a
    nlinarith only [hap, congrArg (fun x : ℤ => x ^ 2) hA,
      congrArg (fun x : ℤ => x ^ 2) hL]
  have hgpos : 0 < Int.gcd A L := by
    by_contra! h
    have hac := (Int.gcd_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)).1
    omega
  obtain ⟨g, x, y, hg, hxy, hAx, hLy⟩ := Int.exists_gcd_one' hgpos
  have hgcast : 0 < (g : ℤ) := by exact_mod_cast hg
  have hgcd : Int.gcd A L = g := by
    rw [hAx, hLy, Int.gcd_mul_right, hxy, Int.natAbs_natCast, one_mul]
  have hgc := htrip.gcd_dvd
  rw [hgcd] at hgc
  obtain ⟨c, hac⟩ := hgc
  have hx : 0 < x := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg h hgcast.le)) (hAx ▸ hApos)
  have hy : 0 < y := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg h hgcast.le)) (hLy ▸ hLpos)
  have hc : 0 < c := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hgcast.le h)) (hac ▸ ha)
  have htrip' : PythagoreanTriple x y c := by
    apply (PythagoreanTriple.mul_iff (g : ℤ) hgcast.ne').mp
    rw [hAx, hLy, hac] at htrip
    simpa only [mul_comm (g : ℤ)] using htrip
  have hs : s = (g : ℤ) * (x + y) := by
    rw [hAx] at hA
    rw [hLy] at hL
    linarith only [hA, hL, show (g : ℤ) * (x + y) = x * g + y * g by ring]
  have hgodd : (g : ℤ) % 2 = 1 := by
    rcases Int.emod_two_eq_zero_or_one (g : ℤ) with he | ho
    · have hg2 : (2 : ℤ) ∣ (g : ℤ) := Int.dvd_of_emod_eq_zero he
      have hs2 : (2 : ℤ) ∣ s := hs ▸ dvd_mul_of_dvd_left hg2 (x + y)
      have h0 := Int.emod_eq_zero_of_dvd hs2
      omega
    · exact ho
  have hgr : (g : ℤ) ∣ r := by
    refine ⟨x - y, ?_⟩
    rw [hAx] at hA
    rw [hLy] at hL
    linarith only [hA, hL, show (g : ℤ) * (x - y) = x * g - y * g by ring]
  have hgs : (g : ℤ) ∣ s := ⟨x + y, hs⟩
  have hgrs : (g : ℤ) = Int.gcd r s := by
    refine Int.gcd_greatest hgcast.le hgr hgs (fun e her hes => ?_)
    have heodd : e % 2 = 1 := by
      rcases Int.emod_two_eq_zero_or_one e with he | he
      · have h2e : (2 : ℤ) ∣ e := Int.dvd_of_emod_eq_zero he
        have hs0 := Int.emod_eq_zero_of_dvd (h2e.trans hes)
        omega
      · exact he
    have hecop : IsCoprime e (2 : ℤ) := ⟨1, -(e / 2), by omega⟩
    have heA : e ∣ A := hecop.dvd_of_dvd_mul_left (by simpa only [hA] using dvd_add hes her)
    have heL : e ∣ L := hecop.dvd_of_dvd_mul_left (by simpa only [hL] using dvd_sub hes her)
    simpa only [hgcd] using Int.dvd_coe_gcd heA heL
  have hgas : (g : ℤ) = Int.gcd a s := by
    refine Int.gcd_greatest hgcast.le ⟨c, hac⟩ hgs (fun e hea hes => ?_)
    have heR : e ∣ r := by
      apply (Int.pow_dvd_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp
      rw [show r ^ 2 = 2 * a ^ 2 - s ^ 2 by linarith only [hap]]
      exact dvd_sub (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hea 2) 2)
        (pow_dvd_pow_of_dvd hes 2)
    simpa only [← hgrs] using Int.dvd_coe_gcd heR hes
  have hprod : 4 * U = (g : ℤ) ^ 2 * (x * y) := by
    have hmul := congrArg₂ (· * ·) hA hL
    rw [hAx, hLy] at hmul
    nlinarith only [hmul, hd]
  suffices
      ∃ m n : ℤ, 0 ≤ m ∧ Int.gcd m n = 1 ∧ m % 2 ≠ n % 2 ∧
        c = m ^ 2 + n ^ 2 ∧
        ((x = m ^ 2 - n ^ 2 ∧ y = 2 * m * n) ∨
        (y = m ^ 2 - n ^ 2 ∧ x = 2 * m * n)) by
    obtain ⟨m, n, hm, hcop, hpar, hc', ⟨hxo, hye⟩ | ⟨hyo, hxe⟩⟩ := this
    · have hn : 0 < n := by
        by_contra! h
        have hh := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2 * m by omega) h
        omega
      have hnm : n < m := by
        by_contra! h
        have hh := mul_nonneg (show 0 ≤ n - m by omega) (show 0 ≤ n + m by omega)
        nlinarith only [hx, hxo, hh]
      refine ⟨g, m, n, hgcast, hgodd, hn, hnm, Int.isCoprime_iff_gcd_eq_one.mpr hcop,
        hpar, hgrs, hgas, ?_, ?_, ?_⟩
      · rw [hs, hxo, hye]
      · rw [hac, hc']
      · rw [hxo, hye] at hprod
        nlinarith only [hprod]
    · have hn : 0 < n := by
        by_contra! h
        have hh := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2 * m by omega) h
        omega
      have hnm : n < m := by
        by_contra! h
        have hh := mul_nonneg (show 0 ≤ n - m by omega) (show 0 ≤ n + m by omega)
        nlinarith only [hy, hyo, hh]
      refine ⟨g, m, n, hgcast, hgodd, hn, hnm, Int.isCoprime_iff_gcd_eq_one.mpr hcop,
        hpar, hgrs, hgas, ?_, ?_, ?_⟩
      · rw [hs, hxe, hyo, add_comm (2 * m * n)]
      · rw [hac, hc']
      · rw [hxe, hyo] at hprod
        nlinarith only [hprod]
  rcases htrip'.even_odd_of_coprime hxy with ⟨he, ho⟩ | ⟨ho, he⟩
  · obtain ⟨m, n, hm, hn, hz, hcop, hpar, hnonneg⟩ :=
      htrip'.symm.coprime_classification' (by rwa [Int.gcd_comm]) ho hc
    exact ⟨m, n, hnonneg, hcop, by omega, hz, Or.inr ⟨hm, hn⟩⟩
  · obtain ⟨m, n, hm, hn, hz, hcop, hpar, hnonneg⟩ :=
      htrip'.coprime_classification' hxy ho hc
    exact ⟨m, n, hnonneg, hcop, by omega, hz, Or.inl ⟨hm, hn⟩⟩

private theorem three_prime_factors_of_coprime_divisors {X Y Z U : ℤ}
    (hx : 1 < X) (hy : 1 < Y) (hz : 1 < Z) (hu : U ≠ 0)
    (hxU : X ∣ U) (hyU : Y ∣ U) (hzU : Z ∣ U)
    (hxy : IsCoprime X Y) (hxz : IsCoprime X Z) (hyz : IsCoprime Y Z) :
    3 ≤ U.natAbs.primeFactors.card := by
  have prime_witness (x : ℤ) (h : 1 < x) :
      ∃ q : ℕ, q.Prime ∧ (q : ℤ) ∣ x := by
    have hx' : x.natAbs ≠ 1 := by
      have he := Int.natAbs_of_nonneg (show 0 ≤ x by omega)
      omega
    obtain ⟨q, hq, hqx⟩ := Nat.exists_prime_and_dvd hx'
    exact ⟨q, hq, Int.natCast_dvd.mpr hqx⟩
  obtain ⟨q₁, hp₁, h₁⟩ := prime_witness X hx
  obtain ⟨q₂, hp₂, h₂⟩ := prime_witness Y hy
  obtain ⟨q₃, hp₃, h₃⟩ := prime_witness Z hz
  have distinct {x y : ℤ} {i j : ℕ} (hp : i.Prime)
      (hc : IsCoprime x y) (hi : (i : ℤ) ∣ x) (hj : (j : ℤ) ∣ y) : i ≠ j := by
    rintro rfl
    exact hp.ne_one (by simpa using Int.isUnit_iff_natAbs_eq.mp (hc.isUnit_of_dvd' hi hj))
  have h12 := distinct hp₁ hxy h₁ h₂
  have h13 := distinct hp₁ hxz h₁ h₃
  have h23 := distinct hp₂ hyz h₂ h₃
  have hmem {q : ℕ} (hp : q.Prime) (hq : (q : ℤ) ∣ U) : q ∈ U.natAbs.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, Int.natCast_dvd.mp hq, Int.natAbs_ne_zero.mpr hu⟩
  let selection : Finset ℕ := {q₁, q₂, q₃}
  have hcard : selection.card = 3 := by simp [selection, h12, h13, h23]
  rw [← hcard]
  apply Finset.card_le_card
  intro q hq
  simp only [selection, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl
  · exact hmem hp₁ (h₁.trans hxU)
  · exact hmem hp₂ (h₂.trans hyU)
  · exact hmem hp₃ (h₃.trans hzU)

/-- A scaled primitive Pythagorean product has at least three distinct prime
divisors, except for the two smallest parameter pairs. -/
theorem progression_prime_factors {m n k U : ℤ}
    (hn : 0 < n) (hmn : n < m) (hk : 0 < k)
    (hpar : m % 2 ≠ n % 2) (hcop : IsCoprime m n)
    (hprod : 2 * U = k * (m * n * (m - n) * (m + n))) :
    (m = 2 ∧ n = 1) ∨ (m = 3 ∧ n = 2) ∨ 3 ≤ U.natAbs.primeFactors.card := by
  by_cases h2 : m = 2 ∧ n = 1
  · exact Or.inl h2
  by_cases h3 : m = 3 ∧ n = 2
  · exact Or.inr (Or.inl h3)
  right
  right
  let R := m - n
  let S := m + n
  have hR : 0 < R := by dsimp [R]; omega
  have hS : 1 < S := by dsimp [S]; omega
  obtain ⟨u, v, huv⟩ := hcop
  have hmnCop : IsCoprime m n := ⟨u, v, huv⟩
  have hmr : IsCoprime m R :=
    ⟨u + v, -v, by dsimp [R]; linear_combination huv⟩
  have hms : IsCoprime m S :=
    ⟨u - v, v, by dsimp [S]; linear_combination huv⟩
  have hnr : IsCoprime n R :=
    ⟨v + u, u, by dsimp [R]; linear_combination huv⟩
  have hns : IsCoprime n S :=
    ⟨v - u, u, by dsimp [S]; linear_combination huv⟩
  have hr2 : IsCoprime R (2 : ℤ) := by
    refine ⟨1, -(R / 2), ?_⟩
    have hp : R % 2 = 1 := by dsimp [R]; omega
    omega
  have hrs : IsCoprime R S := by
    obtain ⟨x, y, hxy⟩ := hr2.mul_right hnr.symm
    exact ⟨x - y, y, by dsimp [R, S] at *; linear_combination hxy⟩
  have normFactors :
      ∃ M N : ℤ, 0 < M ∧ 0 < N ∧ m ≤ 2 * M ∧ n ≤ 2 * N ∧ M ∣ m ∧ N ∣ n ∧
        U = k * (M * N * R * S) := by
    by_cases he : m % 2 = 0
    · have hv' : m = 2 * (m / 2) := by omega
      have heq := congrArg (fun a : ℤ => k * (a * n * R * S)) hv'
      refine ⟨m / 2, n, by omega, hn, by omega, by omega, ⟨2, by omega⟩, dvd_refl _, ?_⟩
      dsimp [R, S] at *
      nlinarith only [hprod, heq]
    · have hv' : n = 2 * (n / 2) := by omega
      have heq := congrArg (fun a : ℤ => k * (m * a * R * S)) hv'
      refine ⟨m, n / 2, by omega, by omega, by omega, by omega, dvd_refl _, ⟨2, by omega⟩, ?_⟩
      dsimp [R, S] at *
      nlinarith only [hprod, heq]
  obtain ⟨M, N, hM, hN, hMd, hNd, hMm, hNn, hU⟩ := normFactors
  have hU0 : U ≠ 0 := by rw [hU]; positivity
  have hMdvd : M ∣ U := ⟨k * N * R * S, by rw [hU]; ring⟩
  have hNdvd : N ∣ U := ⟨k * M * R * S, by rw [hU]; ring⟩
  have hRdvd : R ∣ U := ⟨k * M * N * S, by rw [hU]; ring⟩
  have hSdvd : S ∣ U := ⟨k * M * N * R, by rw [hU]; ring⟩
  have hM' : 1 < M := by omega
  by_cases hR' : 1 < R
  · exact three_prime_factors_of_coprime_divisors hM' hR' hS hU0 hMdvd hRdvd hSdvd
      (hmr.of_isCoprime_of_dvd_left hMm) (hms.of_isCoprime_of_dvd_left hMm) hrs
  · have hN' : 1 < N := by dsimp [R] at hR'; omega
    exact three_prime_factors_of_coprime_divisors hM' hN' hS hU0 hMdvd hNdvd hSdvd
      (hmnCop.mono hMm hNn) (hms.of_isCoprime_of_dvd_left hMm) (hns.of_isCoprime_of_dvd_left hNn)

/-- The same exception list applies after division by the full scale factor. -/
theorem normalized_progression_prime_factors {m n k U : ℤ}
    (hn : 0 < n) (hmn : n < m) (hk : 0 < k)
    (hpar : m % 2 ≠ n % 2) (hcop : IsCoprime m n)
    (hprod : 2 * U = k * (m * n * (m - n) * (m + n))) :
    (m = 2 ∧ n = 1) ∨ (m = 3 ∧ n = 2) ∨ 3 ≤ (U / k).natAbs.primeFactors.card := by
  let D := m * n * (m - n) * (m + n)
  have hD : (2 : ℤ) ∣ D := by
    have hmn2 : (2 : ℤ) ∣ m * n := by
      rcases Int.emod_two_eq_zero_or_one m with he | ho
      · exact dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero he) n
      · exact dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero (by omega)) m
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hmn2 (m - n)) (m + n)
  obtain ⟨V, hV⟩ := hD
  have hUV : U = k * V := by
    change 2 * U = k * D at hprod
    rw [hV] at hprod
    nlinarith only [hprod]
  have hnorm : 2 * (U / k) = 1 * D := by
    rw [hUV, mul_comm k V, Int.mul_ediv_cancel _ hk.ne', one_mul, hV]
  exact progression_prime_factors hn hmn (by decide) hpar hcop hnorm

private theorem primes_at_least_two {B : ℕ} (hB : 2 ≤ B) : 2 ≤ primes (B : ℤ) := by
  unfold primes
  refine Finset.single_le_sum (f := fun i : ℤ => i) ?_ (a := (2 : ℤ)) ?_
  · intro i hi
    exact le_trans (by decide) (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).1
  · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by exact_mod_cast hB⟩, by decide⟩

private theorem exclude_small_shapes {B : ℕ} {g : ℤ} (hB : 3 ≤ B) (hcomp : ¬ B.Prime)
    (hg : 0 < g) (hgo : g % 2 = 1)
    (shape :
      (primes (B : ℤ) = 3 * g ^ 2 ∧
        (2 * (B : ℤ) + 1 = 5 * g ∨ 2 * (B : ℤ) + 1 = 7 * g)) ∨
      (primes (B : ℤ) = 15 * g ^ 2 ∧
        (2 * (B : ℤ) + 1 = 13 * g ∨ 2 * (B : ℤ) + 1 = 17 * g))) : False := by
  have hbound := DirectionOfTwentyEight.prime_sum_bound B hB
  rcases shape with ⟨hU, hcenter⟩ | ⟨hU, hcenter⟩
  · by_cases hge : 5 ≤ g
    · have hlin : 2 * (B : ℤ) ≤ 7 * g - 1 := by omega
      have hsq := mul_nonneg (show 0 ≤ 7 * g - 1 - 2 * (B : ℤ) by omega)
        (show 0 ≤ 7 * g - 1 + 2 * (B : ℤ) by omega)
      have hpoly : 0 < 23 * g ^ 2 - 42 * g - 113 := by
        nlinarith only [hge, sq_nonneg (g - 5)]
      rw [hU] at hbound
      nlinarith only [hlin, hsq, hpoly, hbound]
    · have hcases : B = 3 ∨ B = 7 ∨ B = 10 := by omega
      rcases hcases with rfl | rfl | rfl
      · exact hcomp (by decide)
      · exact hcomp (by decide)
      · have hscale : g = 3 := by omega
        have actual : primes (10 : ℤ) = 17 := by decide +kernel
        simp [hscale, actual] at hU
  · by_cases hge : 3 ≤ g
    · have hlin : 2 * (B : ℤ) ≤ 17 * g - 1 := by omega
      have hsq := mul_nonneg (show 0 ≤ 17 * g - 1 - 2 * (B : ℤ) by omega)
        (show 0 ≤ 17 * g - 1 + 2 * (B : ℤ) by omega)
      have hpoly : 0 < 71 * g ^ 2 - 102 * g - 113 := by
        nlinarith only [hge, sq_nonneg (g - 3)]
      rw [hU] at hbound
      nlinarith only [hlin, hsq, hpoly, hbound]
    · have hscale : g = 1 := by omega
      have hcases : B = 6 ∨ B = 8 := by omega
      rcases hcases with rfl | rfl
      · have actual : primes (6 : ℤ) = 10 := by decide +kernel
        simp [hscale, actual] at hU
      · have actual : primes (8 : ℤ) = 17 := by decide +kernel
        simp [hscale, actual] at hU

private theorem lt_of_positive_sq_lt {x y : ℤ} (hx : 0 < x) (hy : 0 < y)
    (h : x ^ 2 < y ^ 2) : x < y := by
  by_contra! h'
  have hp := mul_nonneg (show 0 ≤ x - y by omega) (show 0 ≤ x + y by omega)
  nlinarith only [h, hp]

/-- If a genuine overlap is triangular, either square outside discriminant
forces three prime divisors in both the raw and the normalized lower sum. -/
theorem overlap_square_prime_support {p B : ℕ} (hp : p.Prime) (hcomp : ¬ B.Prime)
    (hoverlap : primes (p : ℤ) = others (B : ℤ))
    (htriangle : ∃ a : ℤ, a ^ 2 = 8 * primes (p : ℤ) + 1) :
    (∀ r : ℤ, r ^ 2 = 8 * (primes (p : ℤ) - primes (B : ℤ)) + 1 →
      3 ≤ (primes (B : ℤ)).natAbs.primeFactors.card ∧
      3 ≤ (primes (B : ℤ) / (Int.gcd r (2 * (B : ℤ) + 1) : ℤ) ^ 2).natAbs.primeFactors.card) ∧
    (∀ s : ℤ, s ^ 2 = 8 * (primes (p : ℤ) + 2 * primes (B : ℤ)) + 1 →
      3 ≤ (primes (B : ℤ)).natAbs.primeFactors.card ∧
      3 ≤ (primes (B : ℤ) / (Int.gcd (2 * (B : ℤ) + 1) s : ℤ) ^ 2).natAbs.primeFactors.card) := by
  have hB : 3 ≤ B := by
    by_contra! h
    have hlow := primes_at_least_two hp.two_le
    have hcases : B = 0 ∨ B = 1 ∨ B = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · have actual : others (0 : ℤ) = 0 := by decide +kernel
      change primes (p : ℤ) = others (0 : ℤ) at hoverlap
      rw [actual] at hoverlap
      omega
    · have actual : others (1 : ℤ) = 1 := by decide +kernel
      change primes (p : ℤ) = others (1 : ℤ) at hoverlap
      rw [actual] at hoverlap
      omega
    · exact hcomp (by decide)
  let U := primes (B : ℤ)
  let Y := primes (p : ℤ)
  let b := 2 * (B : ℤ) + 1
  have h2 : 2 ≤ U := primes_at_least_two (by omega)
  have hb : 0 < b := by dsimp [b]; omega
  have hbo : b % 2 = 1 := by dsimp [b]; omega
  have hb2 : b ^ 2 = 8 * (Y + U) + 1 := by
    dsimp [b, Y, U]
    nlinarith only [partition (B : ℤ), twice_total B, hoverlap]
  have support {r a s : ℤ} (hrs : r < s) (hr : 0 < r) (ha : 0 < a)
      (hro : r % 2 = 1) (hso : s % 2 = 1)
      (hsq : s ^ 2 + r ^ 2 = 2 * a ^ 2) (hstep : s ^ 2 - r ^ 2 = 16 * U)
      (hcut : b = a ∨ b = s) :
      3 ≤ U.natAbs.primeFactors.card ∧
      3 ≤ (U / (Int.gcd r s : ℤ) ^ 2).natAbs.primeFactors.card ∧
      3 ≤ (U / (Int.gcd a s : ℤ) ^ 2).natAbs.primeFactors.card := by
    obtain ⟨g, m, n, hg, hgo, hn, hnm, hcop, hpar, hgrs, hgas, hs, ha', hprod⟩ :=
      progression_parameters hr ha hrs hro hso hsq hstep
    have hsmall (hex : (m = 2 ∧ n = 1) ∨ (m = 3 ∧ n = 2)) : False := by
      apply exclude_small_shapes hB hcomp hg hgo
      rcases hex with ⟨hm, hn'⟩ | ⟨hm, hn'⟩
      · left
        rw [hm, hn'] at hs ha' hprod
        norm_num at hs ha' hprod
        exact ⟨by change U = _; nlinarith only [hprod], by dsimp [b] at hcut; omega⟩
      · right
        rw [hm, hn'] at hs ha' hprod
        norm_num at hs ha' hprod
        exact ⟨by change U = _; nlinarith only [hprod], by dsimp [b] at hcut; omega⟩
    have hg2 : 0 < g ^ 2 := by positivity
    have hraw : 3 ≤ U.natAbs.primeFactors.card := by
      rcases progression_prime_factors hn hnm hg2 hpar hcop hprod with h | h | h
      · exact (hsmall (Or.inl h)).elim
      · exact (hsmall (Or.inr h)).elim
      · exact h
    have hnorm : 3 ≤ (U / g ^ 2).natAbs.primeFactors.card := by
      rcases normalized_progression_prime_factors hn hnm hg2 hpar hcop hprod with h | h | h
      · exact (hsmall (Or.inl h)).elim
      · exact (hsmall (Or.inr h)).elim
      · exact h
    exact ⟨hraw, by simpa only [hgrs] using hnorm, by simpa only [hgas] using hnorm⟩
  obtain ⟨a, ha⟩ := htriangle
  have ha2 : |a| ^ 2 = 8 * Y + 1 := by rw [sq_abs]; exact ha
  have ha0 : 0 < |a| := abs_pos.mpr (by rintro rfl; norm_num at ha2; omega)
  constructor
  · intro r hr
    have hr2 : |r| ^ 2 = 8 * (Y - U) + 1 := by rw [sq_abs]; exact hr
    have hr0 : 0 < |r| := abs_pos.mpr (by rintro rfl; norm_num at hr2; omega)
    have hsupport := support (lt_of_positive_sq_lt hr0 hb (by linarith only [hr2, hb2, h2]))
      hr0 ha0 (odd_of_square hr2) hbo (by linarith only [hb2, hr2, ha2])
      (by linarith only [hb2, hr2]) (Or.inr rfl)
    exact ⟨hsupport.1, by simpa only [Int.gcd_def, Int.natAbs_abs, b, U] using hsupport.2.1⟩
  · intro s hs
    have hs2 : |s| ^ 2 = 8 * (Y + 2 * U) + 1 := by rw [sq_abs]; exact hs
    have hs0 : 0 < |s| := abs_pos.mpr (by rintro rfl; norm_num at hs2; omega)
    have hsupport := support (lt_of_positive_sq_lt ha0 hs0 (by linarith only [ha2, hs2, h2]))
      ha0 hb (odd_of_square ha2) (odd_of_square hs2) (by linarith only [hb2, ha2, hs2])
      (by linarith only [ha2, hs2]) (Or.inl rfl)
    exact ⟨hsupport.1, by simpa only [Int.gcd_def, Int.natAbs_abs, b, U] using hsupport.2.2⟩

/-- One square outside discriminant and at most two prime divisors of the
actual lower prime sum exclude a triangular overlap at every height. -/
theorem overlap_nonsquare {p B : ℕ} (hp : p.Prime) (hcomp : ¬ B.Prime)
    (hoverlap : primes (p : ℤ) = others (B : ℤ))
    (hfew : (primes (B : ℤ)).natAbs.primeFactors.card ≤ 2)
    (houter :
      (∃ r : ℤ, r ^ 2 = 8 * (primes (p : ℤ) - primes (B : ℤ)) + 1) ∨
      (∃ s : ℤ, s ^ 2 = 8 * (primes (p : ℤ) + 2 * primes (B : ℤ)) + 1)) :
    ¬ ∃ a : ℤ, a ^ 2 = 8 * primes (p : ℤ) + 1 := by
  intro htriangle
  obtain ⟨hleft, hright⟩ := overlap_square_prime_support hp hcomp hoverlap htriangle
  rcases houter with ⟨r, hr⟩ | ⟨s, hs⟩
  · have h := (hleft r hr).1
    omega
  · have h := (hright s hs).1
    omega

/-- The obstruction still applies when the raw lower sum has additional
prime factors belonging to the known common square scale. -/
theorem overlap_nonsquare_normalized {p B : ℕ} (hp : p.Prime) (hcomp : ¬ B.Prime)
    (hoverlap : primes (p : ℤ) = others (B : ℤ))
    (houter :
      (∃ r : ℤ, r ^ 2 = 8 * (primes (p : ℤ) - primes (B : ℤ)) + 1 ∧
        (primes (B : ℤ) / (Int.gcd r (2 * (B : ℤ) + 1) : ℤ) ^ 2).natAbs.primeFactors.card ≤ 2) ∨
      (∃ s : ℤ, s ^ 2 = 8 * (primes (p : ℤ) + 2 * primes (B : ℤ)) + 1 ∧
        (primes (B : ℤ) / (Int.gcd (2 * (B : ℤ) + 1) s : ℤ) ^ 2).natAbs.primeFactors.card ≤ 2)) :
    ¬ ∃ a : ℤ, a ^ 2 = 8 * primes (p : ℤ) + 1 := by
  intro htriangle
  obtain ⟨hleft, hright⟩ := overlap_square_prime_support hp hcomp hoverlap htriangle
  rcases houter with ⟨r, hr, hfew⟩ | ⟨s, hs, hfew⟩
  · have h := (hleft r hr).2
    omega
  · have h := (hright s hs).2
    omega

#print axioms progression_parameters
#print axioms progression_prime_factors
#print axioms normalized_progression_prime_factors
#print axioms overlap_square_prime_support
#print axioms overlap_nonsquare
#print axioms overlap_nonsquare_normalized

end OMA.S_mo_212985.OneOuterSquare
