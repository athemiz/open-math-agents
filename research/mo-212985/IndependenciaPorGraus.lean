import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

namespace OMA.S_mo_212985.DegreeIndependence

open Polynomial
open scoped Function

private theorem second_exponent_eq {l i j i' j' : ℕ} (hl : 0 < l)
    (hj : j < l) (hj' : j' < l)
    (same : i*l + (l-1)*j = i'*l + (l-1)*j') : j = j' := by
  have expand (a b : ℕ) : l*(a+b) = a*l + (l-1)*b + b := by
    calc
      l*(a+b) = a*l + ((l-1)+1)*b := by rw [Nat.sub_add_cancel (by omega : 1 ≤ l)]; ring
      _ = _ := by ring
  have add_same : l*(i+j)+j' = l*(i'+j')+j := by
    rw [expand, expand, same]
    ac_rfl
  have residues := congrArg (fun m : ℕ => m % l) add_same
  simpa only [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hj'] using residues.symm

variable {K : Type*} [CommRing K] [IsDomain K]

/-- Evaluate the coefficient polynomials at A and the outer variable at D.
Distinct outer exponents below l give distinct degrees modulo l. -/
theorem eval_difference_ne_zero {l : ℕ} (hl : 2 ≤ l) {A D : Polynomial K}
    (hA : A.natDegree = l) (hD : D.natDegree = l-1)
    {Q : Polynomial (Polynomial K)} (hQ : Q ≠ 0) (bound : Q.natDegree < l) :
    Q.eval₂ (Polynomial.compRingHom A) D ≠ 0 := by
  classical
  let term (j : ℕ) := (Q.coeff j).comp A * D^j
  have sum_eval : Q.eval₂ (Polynomial.compRingHom A) D = ∑ j ∈ Q.support, term j := by
    simp only [Polynomial.eval₂_eq_sum, Polynomial.sum, Polynomial.coe_compRingHom_apply, term]
  have degree_pos : 0 < A.natDegree := by omega
  have D_ne : D ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (n:=0) (by omega)
  have term_ne (j : ℕ) (hj : j ∈ Q.support) : term j ≠ 0 := by
    have coefficient_ne := Polynomial.mem_support_iff.mp hj
    apply mul_ne_zero _ (pow_ne_zero _ D_ne)
    intro impossible
    rcases Polynomial.comp_eq_zero_iff.mp impossible with zero | ⟨_, const⟩
    · exact coefficient_ne zero
    · have nat := congrArg Polynomial.natDegree const
      rw [Polynomial.natDegree_C] at nat
      omega
  have term_degree (j : ℕ) (hj : j ∈ Q.support) :
      (term j).natDegree = (Q.coeff j).natDegree*l + (l-1)*j := by
    simp only [term, Polynomial.natDegree_mul (left_ne_zero_of_mul (term_ne j hj)) (pow_ne_zero _ D_ne),
      Polynomial.natDegree_comp, Polynomial.natDegree_pow, hA, hD, Nat.mul_comm j (l-1)]
  have separated : Set.Pairwise {j | j ∈ Q.support ∧ term j ≠ 0} (Ne on degree ∘ term) := by
    intro i hi j hj diff equal
    change (term i).degree = (term j).degree at equal
    rw [Polynomial.degree_eq_natDegree hi.2, Polynomial.degree_eq_natDegree hj.2] at equal
    have nat_equal : (term i).natDegree = (term j).natDegree :=
      WithBot.coe_injective equal
    rw [term_degree i hi.1, term_degree j hj.1] at nat_equal
    apply diff
    exact second_exponent_eq (by omega)
      ((Polynomial.le_natDegree_of_mem_supp i hi.1).trans_lt bound)
      ((Polynomial.le_natDegree_of_mem_supp j hj.1).trans_lt bound) nat_equal
  have top_degree := Polynomial.degree_sum_eq_of_disjoint term Q.support separated
  intro zero
  rw [← sum_eval, zero, Polynomial.degree_zero] at top_degree
  have hj : Q.natDegree ∈ Q.support := Polynomial.natDegree_mem_support_of_nonzero hQ
  have top_bound : (term Q.natDegree).degree ≤ Q.support.sup (fun j => (term j).degree) :=
    Finset.le_sup (f := fun j => (term j).degree) hj
  rw [← top_degree] at top_bound
  exact term_ne Q.natDegree hj (Polynomial.degree_eq_bot.mp (le_bot_iff.mp top_bound))

/-- For degree A = l and degree (V-A) = l-1, substitution into a nonzero
bivariate polynomial of outer (V) degree less than l is nonzero. -/
theorem no_relation_of_small_outer_degree {l : ℕ} (hl : 2 ≤ l) {A V : Polynomial K}
    (hA : A.natDegree = l) (difference : (V-A).natDegree = l-1)
    {P : Polynomial (Polynomial K)} (hP : P ≠ 0) (bound : P.natDegree < l) :
    P.eval₂ (Polynomial.compRingHom A) V ≠ 0 := by
  let Q := Polynomial.taylor (X : Polynomial K) P
  have hQ : Q ≠ 0 := fun h => hP ((Polynomial.taylor_eq_zero _ _).mp h)
  have boundQ : Q.natDegree < l := by
    simpa only [Q, Polynomial.natDegree_taylor] using bound
  have result := eval_difference_ne_zero hl hA difference hQ boundQ
  have translated : Q.eval₂ (Polynomial.compRingHom A) (V-A) =
      P.eval₂ (Polynomial.compRingHom A) V := by
    rw [show Q = P.comp (X + C (X : Polynomial K)) from rfl, Polynomial.eval₂_comp,
      Polynomial.eval₂_add, Polynomial.eval₂_X, Polynomial.eval₂_C,
      Polynomial.coe_compRingHom_apply, Polynomial.X_comp, sub_add_cancel]
  rw [translated] at result
  exact result

/-- Finite-field form of the modular independence bound. -/
theorem no_relation_over_prime_field {l : ℕ} [Fact l.Prime] {A V : Polynomial (ZMod l)}
    (hA : A.natDegree = l) (difference : (V-A).natDegree = l-1)
    {P : Polynomial (Polynomial (ZMod l))} (hP : P ≠ 0) (bound : P.natDegree < l) :
    P.eval₂ (Polynomial.compRingHom A) V ≠ 0 :=
  no_relation_of_small_outer_degree (Nat.Prime.two_le Fact.out) hA difference hP bound

#print axioms eval_difference_ne_zero
#print axioms no_relation_of_small_outer_degree
#print axioms no_relation_over_prime_field

end OMA.S_mo_212985.DegreeIndependence
