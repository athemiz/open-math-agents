import GeometriaDoCofatorMinimo
import ParteLivreDoProduto
import EnumeraCofatorMinimo
import FatoresPrimitivos

namespace OMA.S_mo_212985.PrimitiveCofactor

open Progress

/-- A classification for the original prime, nonprime and triangular prefix sums.
The power removed can be any power of the designated prime. -/
theorem small_primitive_cofactor_iff {t b p r k y : ℕ}
    (hb : ¬ b.Prime) (pp : p.Prime) (hr : r.Prime)
    (hitP : total (t:ℤ) = primes (p:ℤ)) (hitC : total (t:ℤ) = others (b:ℤ)) :
    (y ≤ 37 ∧ primitiveProduct t b p = r^k*y) ↔
      t=7 ∧ b=9 ∧ p=11 ∧ r=19 ∧ k=1 ∧ y=34 := by
  constructor
  · rintro ⟨small, stripped⟩
    by_cases bounded : total (t:ℤ) ≤ 8729068693022
    · have mem : total t ∈ integerSums ∩ nonprimeSums ∩ primeSums :=
        ⟨⟨⟨(t : ℤ),rfl⟩,⟨(b : ℤ),by simpa using hb,hitC⟩⟩,
          ⟨(p : ℤ),by simpa using pp,hitP⟩⟩
      have val := BitSieve.Certified.Sixteen.closed_range (total t) mem bounded
      obtain ⟨rfl,rfl,rfl⟩ := endpoints_at_28 pp val hitP hitC
      rw [show primitiveProduct 7 9 11 = 646 by decide +kernel] at stripped
      exact ⟨rfl,rfl,rfl,small_cofactor_646 hr small stripped⟩
    · obtain ⟨s⟩ := normalized_geometry_of_large_hit hitP hitC (lt_of_not_ge bounded)
      let Q := primitiveProduct t b p
      have pos := s.h_pos
      have large := s.j_large
      have above := s.d_lower
      have balance := s.balance
      have bh : 0 < b-t := by rw [s.h_eq]; exact Nat.mul_pos s.g_pos pos
      have ph : 0 < p-t := by
        rw [s.D_eq]
        exact Nat.mul_pos s.g_pos (lt_of_lt_of_le pos s.h_le_D)
      have center : centerGcd t b p = s.g :=
        (centerGcd_eq_factors (by omega) (by omega)).trans s.g_eq.symm
      have prod : s.h*s.J*s.D*s.E = 4*Q := by
        dsimp only [Q, primitiveProduct]
        rw [center]
        exact normalized_product_eq s.g_pos s.prime_product s.nonprime_product
          s.lower_odd s.upper_odd
      have hD := lower_product_le_four_mul s.h_pos (by omega) s.h_le_D balance
        s.primitive prod hr stripped
      have ypos : 0<y := by
        by_contra! bad
        have yz : y=0 := by omega
        have lower := Nat.mul_pos s.h_pos (lt_of_lt_of_le s.h_pos s.h_le_D)
        omega
      exfalso
      apply TerminalBound.no_small_primitive_cofactor_37
        (h := s.h) (J := s.J) (D := s.D) (E := s.E) (r := r) (k := k) (y := y)
        s.h_pos large (by omega) (by omega)
        (by omega) (Nat.odd_iff.mp s.lower_odd) hr ypos small
      have divide : s.h*s.J*s.D*s.E/4 = Q := by omega
      exact divide.trans stripped
  · rintro ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    decide +kernel

theorem primitive_cofactor_minimum {t b p r k y : ℕ}
    (hb : ¬ b.Prime) (pp : p.Prime) (hr : r.Prime)
    (hitP : total (t:ℤ) = primes (p:ℤ)) (hitC : total (t:ℤ) = others (b:ℤ))
    (stripped : primitiveProduct t b p = r^k*y) :
    34 ≤ y := by
  by_contra! lower
  have classified := (small_primitive_cofactor_iff hb pp hr hitP hitC).mp ⟨by omega,stripped⟩
  omega

/-- Classification for the cofactor after the full power of a prime is removed. -/
theorem full_cofactor_le_37_iff {t b p r : ℕ}
    (hb : ¬ b.Prime) (pp : p.Prime) (hr : r.Prime)
    (hitP : total (t:ℤ) = primes (p:ℤ)) (hitC : total (t:ℤ) = others (b:ℤ)) :
    ordCompl[r] (primitiveProduct t b p) ≤ 37 ↔
      t=7 ∧ b=9 ∧ p=11 ∧ r=19 := by
  constructor
  · intro cap
    obtain ⟨a,b₀,c,d,_⟩ :=
      (small_primitive_cofactor_iff hb pp hr hitP hitC).mp
        ⟨cap,(Nat.ordProj_mul_ordCompl_eq_self (primitiveProduct t b p) r).symm⟩
    exact ⟨a,b₀,c,d⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    decide +kernel

def cofactorValues : Set ℕ :=
    {y : ℕ | ∃ t b p r k : ℕ, ¬ b.Prime ∧ p.Prime ∧ r.Prime ∧
      total (t:ℤ) = primes (p:ℤ) ∧ total (t:ℤ) = others (b:ℤ) ∧
      primitiveProduct t b p = r^k*y}

/-- The minimum is attained at the original three prefixes for 28. -/
theorem least_primitive_cofactor : IsLeast cofactorValues 34 := by
  constructor
  · exact ⟨7,9,11,19,1,by decide,by decide,by decide,by decide,
      by decide,by decide +kernel⟩
  · rintro y ⟨t,b,p,r,k,hb,pp,hr,hitP,hitC,stripped⟩
    exact primitive_cofactor_minimum hb pp hr hitP hitC stripped

/-- Removing 17 from 646 realizes the next distinct cofactor after 34. -/
theorem next_primitive_cofactor : IsLeast (cofactorValues ∩ Set.Ioi 34) 38 := by
  constructor
  · exact ⟨⟨7,9,11,17,1,by decide,by decide,by decide,by decide,
      by decide,by decide +kernel⟩,by decide⟩
  · rintro y ⟨⟨t,b,p,r,k,hb,pp,hr,hitP,hitC,stripped⟩,above⟩
    change 34<y at above
    by_contra! below
    have classified := (small_primitive_cofactor_iff hb pp hr hitP hitC).mp
      ⟨by omega,stripped⟩
    omega

end OMA.S_mo_212985.PrimitiveCofactor

#print axioms OMA.S_mo_212985.PrimitiveCofactor.small_primitive_cofactor_iff
#print axioms OMA.S_mo_212985.PrimitiveCofactor.primitive_cofactor_minimum
#print axioms OMA.S_mo_212985.PrimitiveCofactor.full_cofactor_le_37_iff
#print axioms OMA.S_mo_212985.PrimitiveCofactor.least_primitive_cofactor
#print axioms OMA.S_mo_212985.PrimitiveCofactor.next_primitive_cofactor
