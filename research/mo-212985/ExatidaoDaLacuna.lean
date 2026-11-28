import RestoNoUltimoPrimo
import PesosDeSelberg

namespace OMA.S_mo_212985.TerminalGap.Squared

open Progress TerminalRemainder TwoSquareTest

/-- The quartic evaluated at a candidate divisor for the lower gap. -/
def polynomial (Y U : ℤ) (h : ℕ) : ℤ :=
  (h : ℤ)^4 - (8*Y + 4*U + 1)*(h : ℤ)^2 + 4*U^2

/-- Bounds for the two factors of twice the lower prime prefix. -/
def DivisorWindow (B : ℕ) (U : ℤ) (h J : ℕ) : Prop :=
  0 < h ∧ h ≤ B ∧ B + 1 ≤ J ∧ J ≤ 2*B + 1 ∧ (h : ℤ)*(J : ℤ) = 2*U

theorem polynomial_factor {Y U : ℤ} {h J : ℕ}
    (product : (h : ℤ)*(J : ℤ) = 2*U) :
    polynomial Y U h = (h : ℤ)^2 * (((J : ℤ) - (h : ℤ))^2 - (8*Y+1)) := by
  unfold polynomial
  linear_combination (2*(h : ℤ)^2 - (h : ℤ)*(J : ℤ) - 2*U) * product

private theorem endpoint_reaches (Y : ℤ) : Y ≤ others (endpoint Y) := by
  unfold endpoint
  exact Nat.find_spec (p := fun b : ℕ => Y ≤ others (b : ℤ)) _

private theorem endpoint_at_least_two {Y : ℤ} (pos : 1 < Y) : 2 ≤ endpoint Y := by
  have reached := endpoint_reaches Y
  by_contra! small
  have casesB : endpoint Y = 0 ∨ endpoint Y = 1 := by omega
  rcases casesB with h | h
  · rw [h, show others (0 : ℕ) = 0 by decide] at reached
    omega
  · rw [h, show others (1 : ℕ) = 1 by decide] at reached
    omega

private theorem prime_sum_at_least_two {b : ℕ} (hb : 2 ≤ b) : 2 ≤ primes (b : ℤ) := by
  have mem : (2 : ℤ) ∈ (Finset.Icc 2 (b : ℤ)).filter (fun z => z.toNat.Prime) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,by exact_mod_cast hb⟩,by decide⟩
  unfold primes
  apply Finset.single_le_sum (f := fun z : ℤ => z) _ mem
  intro z hz
  have lo := (Finset.mem_Icc.mp (Finset.mem_filter.mp hz).1).1
  omega

private theorem square_lt_square_of_nonnegative {a b : ℤ} (ha : 0 ≤ a) (hab : a < b) :
    a^2 < b^2 := by
  have positive := mul_pos (sub_pos.mpr hab) (show 0 < b+a by omega)
  nlinarith only [positive]

private theorem integer_roots_of_square_dvd {p B h J : ℕ} {Y U : ℤ}
    (hp : p.Prime) (size : 2*B + 1 < p) (window : DivisorWindow B U h J)
    (y_nonneg : 0 ≤ Y) (y_upper : Y ≤ total (B : ℤ))
    (divisible : (p : ℤ)^2 ∣ polynomial Y U h) :
    ((J : ℤ) - (h : ℤ))^2 = 8*Y+1 := by
  obtain ⟨h_pos, h_le, j_min, j_max, product⟩ := window
  have h_lt : h < p := by omega
  have cop : p.Coprime h := Nat.coprime_of_lt_prime h_pos.ne' h_lt hp
  have copZ := (cop.isCoprime).pow (m := 2) (n := 2)
  rw [polynomial_factor product] at divisible
  have d := copZ.dvd_of_dvd_mul_left divisible
  have r_nonneg : 0 ≤ (J : ℤ) - (h : ℤ) := by omega
  have r_lt : (J : ℤ) - (h : ℤ) < (p : ℤ) := by omega
  have r_sq_lt := square_lt_square_of_nonnegative r_nonneg r_lt
  have b_sq_lt : (2*(B : ℤ)+1)^2 < (p : ℤ)^2 :=
    square_lt_square_of_nonnegative (by positivity) (by omega)
  have eight_total : 8*total (B : ℤ)+1 = (2*(B : ℤ)+1)^2 := by
    nlinarith only [twice_total B]
  have y_sq_lt : 8*Y+1 < (p : ℤ)^2 := by omega
  have abs_lt_bound : |((J : ℤ) - (h : ℤ))^2 - (8*Y+1)| < (p : ℤ)^2 := by
    rw [abs_lt]
    have ylo : 0 ≤ 8*Y+1 := by omega
    have rlo := sq_nonneg ((J : ℤ) - (h : ℤ))
    omega
  exact sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd d abs_lt_bound)

/-- The squared terminal-prime modulus recovers both official square tests
at the canonical nonprime endpoint. -/
theorem square_tests_of_square_dvd {p h J : ℕ} (hp : p.Prime)
    (size : 2*endpoint (primes (p : ℤ)) + 1 < p)
    (window : DivisorWindow (endpoint (primes (p : ℤ)))
      (primes (endpoint (primes (p : ℤ)) : ℤ)) h J)
    (divisible : (p : ℤ)^2 ∣
      polynomial (primes (p : ℤ)) (primes (endpoint (primes (p : ℤ)) : ℤ)) h) :
    squareTest (primes (p : ℤ)) ∧
      squareTest (primes (p : ℤ) + primes (endpoint (primes (p : ℤ)) : ℤ)) := by
  let Y := primes (p : ℤ)
  let B := endpoint Y
  let U := primes (B : ℤ)
  have y_lower : (p : ℤ) ≤ Y := positive_prefix p hp
  have y_pos : 1 < Y := by have := hp.two_le; omega
  have u_pos : 2 ≤ U := prime_sum_at_least_two (endpoint_at_least_two y_pos)
  have above : Y ≤ others (B : ℤ) := endpoint_reaches Y
  have y_upper : Y ≤ total (B : ℤ) := by
    have part : U + others (B : ℤ) = total (B : ℤ) := partition (B : ℤ)
    omega
  have root := integer_roots_of_square_dvd hp size window (by omega : 0 ≤ Y) y_upper divisible
  have h_le_j : h ≤ J := by
    have bounds : DivisorWindow B U h J := window
    exact bounds.2.1.trans (by have := bounds.2.2.1; omega)
  have product : (h : ℤ)*(J : ℤ) = 2*U := window.2.2.2.2
  refine ⟨⟨J-h,?_⟩,⟨J+h,?_⟩⟩
  · rw [Nat.cast_sub h_le_j]
    exact root
  · push_cast
    nlinarith only [root, product]

open Lean Elab Term

/-- Use the existing square/triangle equivalence and strict monotonicity
from the official square test module. -/
local elab "original_square_decl " suffix:ident : term => do
  let env ← getEnv
  let name := "OMA.S_mo_212985.TwoSquareTest".toName ++ suffix.getId
  let mods := ["DoisQuadradosPorPrimo", "work.DoisQuadradosPorPrimo", "outputs.DoisQuadradosPorPrimo"]
  let stems := mods.map (fun m => mkPrivateNameCore m.toName name)
  let some decl := stems.find? env.contains | throwError "missing square test lemma {name}"
  return mkConst decl

/-- An exact hit supplies its true gap and complementary divisor. -/
theorem exists_divisor_filter_of_equalities {p : ℕ} (hp : p.Prime)
    (triangle : ∃ t : ℕ, total (t : ℤ) = primes (p : ℤ))
    (nonprime : others (endpoint (primes (p : ℤ)) : ℤ) = primes (p : ℤ)) :
    ∃ h J : ℕ, DivisorWindow (endpoint (primes (p : ℤ)))
      (primes (endpoint (primes (p : ℤ)) : ℤ)) h J ∧
        (p : ℤ)^2 ∣ polynomial (primes (p : ℤ))
          (primes (endpoint (primes (p : ℤ)) : ℤ)) h := by
  let Y := primes (p : ℤ)
  let B := endpoint Y
  let U := primes (B : ℤ)
  obtain ⟨t, ht⟩ := triangle
  have value_t : total (t : ℤ) = Y := ht
  have value_B : total (B : ℤ) = Y+U := by
    have part : U + others (B : ℤ) = total (B : ℤ) := partition (B : ℤ)
    have hc : others (B : ℤ) = Y := nonprime
    omega
  have y_lower : (p : ℤ) ≤ Y := positive_prefix p hp
  have y_pos : 1 < Y := by have := hp.two_le; omega
  have u_pos : 2 ≤ U := prime_sum_at_least_two (endpoint_at_least_two y_pos)
  have mono : StrictMono (fun n : ℕ => total (n : ℤ)) :=
    original_square_decl triangle_increasing
  have upper_t : t < B :=
    mono.lt_iff_lt.mp (show total (t : ℤ) < total (B : ℤ) by omega)
  let h := B-t
  let J := B+t+1
  have hCast : (h : ℤ) = (B : ℤ) - (t : ℤ) := Nat.cast_sub upper_t.le
  have jCast : (J : ℤ) = (B : ℤ) + (t : ℤ) + 1 := by simp [J]
  have product : (h : ℤ)*(J : ℤ) = 2*U := by
    rw [hCast,jCast]
    nlinarith only [twice_total B, twice_total t, value_B, value_t]
  have root : ((J : ℤ)-(h : ℤ))^2 = 8*Y+1 := by
    rw [jCast,hCast]
    nlinarith only [twice_total t,value_t]
  have bounds : DivisorWindow B U h J :=
    ⟨by dsimp [h]; omega, by dsimp [h]; omega,
      by dsimp [J]; omega, by dsimp [J]; omega, product⟩
  refine ⟨h,J,bounds,?_⟩
  change (p : ℤ)^2 ∣ polynomial Y U h
  rw [polynomial_factor product,root,sub_self,mul_zero]
  exact dvd_zero _

/-- Existence of a divisor passing the squared-modulus filter is equivalent
to the two exact equalities with the prime prefix. -/
theorem divisor_filter_iff_exact {p : ℕ} (hp : p.Prime)
    (size : 2*endpoint (primes (p : ℤ)) + 1 < p) :
    (∃ h J : ℕ, DivisorWindow (endpoint (primes (p : ℤ)))
      (primes (endpoint (primes (p : ℤ)) : ℤ)) h J ∧
      (p : ℤ)^2 ∣ polynomial (primes (p : ℤ))
        (primes (endpoint (primes (p : ℤ)) : ℤ)) h) ↔
    (∃ t : ℕ, total (t : ℤ) = primes (p : ℤ)) ∧
      others (endpoint (primes (p : ℤ)) : ℤ) = primes (p : ℤ) := by
  constructor
  · rintro ⟨h,J,window,divisible⟩
    obtain ⟨first, second⟩ := square_tests_of_square_dvd hp size window divisible
    have yn := positive_prefix p hp
    have y_pos : 0 < primes (p : ℤ) := by have := hp.two_le; omega
    exact ⟨((original_square_decl square_iff_triangle) _).mp first,
      (second_square y_pos).mp second⟩
  · rintro ⟨triangle,nonprime⟩
    exact exists_divisor_filter_of_equalities hp triangle nonprime

/-- The existing Selberg and wheel estimates make the required bound on
the canonical nonprime endpoint unconditional for large terminal indices. -/
theorem endpoint_small_of_large_index (p : ℕ) (large : 2^23 ≤ p) :
    2*endpoint (primes (p : ℤ)) + 1 < p := by
  let b := (2*p+4)/5
  have lower : 8388608 ≤ p := by simpa using large
  have b_size : 2*p ≤ 5*b := by dsimp [b]; omega
  have wheel_size : 1000 ≤ b := by dsimp [b]; omega
  have b_sizeZ : 2*(p : ℤ) ≤ 5*(b : ℤ) := by exact_mod_cast b_size
  have squareB := mul_le_mul b_sizeZ b_sizeZ
    (show (0 : ℤ) ≤ 2*(p : ℤ) by positivity) (show (0 : ℤ) ≤ 5*(b : ℤ) by positivity)
  have atB : primes (p : ℤ) ≤ others (b : ℤ) := by
    nlinarith only [TerminalBound.prime_sum_bound_two_pow_23 p large,
      TerminalBound.wheel_bound_1000 b wheel_size, twice_total b, partition (b : ℤ),
      squareB, sq_nonneg (p : ℤ), Int.natCast_nonneg b]
  have ceiling : endpoint (primes (p : ℤ)) ≤ b := by
    unfold endpoint
    exact Nat.find_min' _ atB
  have short : 2*b+1 < p := by dsimp [b]; omega
  omega

#print axioms square_tests_of_square_dvd
#print axioms divisor_filter_iff_exact
#print axioms endpoint_small_of_large_index

end OMA.S_mo_212985.TerminalGap.Squared
