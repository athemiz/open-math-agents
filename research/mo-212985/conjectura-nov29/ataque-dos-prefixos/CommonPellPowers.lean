import BaseDaProva
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Tactic

namespace OMA.S_mo_212985.CommonPellPowers

open Progress

noncomputable def trace (d u : ℤ) : ℤ := (Polynomial.Chebyshev.T ℤ d).eval u

theorem trace_mul (m n u : ℤ) : trace (m * n) u = trace m (trace n u) := by
  simp only [trace, Polynomial.Chebyshev.T_mul, Polynomial.eval_comp]

theorem trace_two (u : ℤ) : trace 2 u = 2 * u ^ 2 - 1 := by
  simp [trace, Polynomial.Chebyshev.T_two]

private theorem odd_factors (d a b : ℤ) (hd : Odd d) :
    ∃ r s : ℤ, trace d a - trace d b = (a - b) * r ∧
      trace d a + trace d b = (a + b) * s := by
  obtain ⟨r, hr⟩ := Polynomial.sub_dvd_eval_sub a b (Polynomial.Chebyshev.T ℤ d)
  obtain ⟨s, hs⟩ := Polynomial.sub_dvd_eval_sub a (-b) (Polynomial.Chebyshev.T ℤ d)
  have hneg : trace d (-b) = -trace d b := by
    unfold trace
    rw [Polynomial.Chebyshev.T_eval_neg, Int.negOnePow_odd _ hd]
    simp
  change trace d a - trace d (-b) = (a - -b) * s at hs
  rw [hneg] at hs
  exact ⟨r, s, hr, by simpa only [sub_neg_eq_add] using hs⟩

theorem lower_prime_mass {B t : ℕ} {d a b : ℤ} (hd : Odd d)
    (hA : trace d a = 2 * (B : ℤ) + 1) (hK : trace d b = 2 * (t : ℤ) + 1)
    (hlow : total t = others B) :
    ∃ r s : ℤ, 2 * ((B : ℤ) - t) = (a - b) * r ∧
      2 * ((B : ℤ) + t + 1) = (a + b) * s ∧
      8 * primes B = (a ^ 2 - b ^ 2) * r * s := by
  obtain ⟨r, s, hr, hs⟩ := odd_factors d a b hd
  have hm : 8 * primes B = trace d a ^ 2 - trace d b ^ 2 := by
    rw [hA, hK]
    nlinarith only [twice_total B, twice_total t, partition B, hlow]
  refine ⟨r, s, ?_, ?_, ?_⟩
  · rw [hA, hK] at hr
    linarith only [hr]
  · rw [hA, hK] at hs
    linarith only [hs]
  calc
    8 * primes B = trace d a ^ 2 - trace d b ^ 2 := hm
    _ = (trace d a - trace d b) * (trace d a + trace d b) := by ring
    _ = (a ^ 2 - b ^ 2) * r * s := by rw [hr, hs]; ring

theorem lower_prime_mass_double {B t : ℕ} {a b : ℤ}
    (hA : trace 2 a = 2 * (B : ℤ) + 1) (hK : trace 2 b = 2 * (t : ℤ) + 1)
    (hlow : total t = others B) :
    2 * primes B = (a ^ 2 - b ^ 2) * (a ^ 2 + b ^ 2 - 1) := by
  have hm : 8 * primes B = trace 2 a ^ 2 - trace 2 b ^ 2 := by
    rw [hA, hK]
    nlinarith only [twice_total B, twice_total t, partition B, hlow]
  rw [trace_two, trace_two] at hm
  have product :
      (2 * a ^ 2 - 1) ^ 2 - (2 * b ^ 2 - 1) ^ 2 =
        4 * ((a ^ 2 - b ^ 2) * (a ^ 2 + b ^ 2 - 1)) := by ring
  rw [product] at hm
  nlinarith only [hm]

theorem both_prime_mass_traces {B t p : ℕ} {d a b : ℤ}
    (hA : trace d a = 2 * (B : ℤ) + 1) (hK : trace d b = 2 * (t : ℤ) + 1)
    (hlow : total t = others B) (hup : total t = primes p) :
    16 * primes p + 1 = trace d (trace 2 b) ∧
      16 * (primes p + primes B) + 1 = trace d (trace 2 a) := by
  have comm (u : ℤ) : trace d (trace 2 u) = trace 2 (trace d u) := by
    rw [← trace_mul, ← trace_mul, mul_comm d 2]
  constructor
  · rw [comm, hK, trace_two]
    nlinarith only [twice_total t, hup]
  · rw [comm, hA, trace_two]
    nlinarith only [twice_total B, partition B, hlow, hup]

end OMA.S_mo_212985.CommonPellPowers

#print axioms OMA.S_mo_212985.CommonPellPowers.lower_prime_mass
#print axioms OMA.S_mo_212985.CommonPellPowers.lower_prime_mass_double
#print axioms OMA.S_mo_212985.CommonPellPowers.both_prime_mass_traces
