import ClassificacaoDoCofatorMinimo

open OMA.S_mo_212985.Progress OMA.S_mo_212985.PrimitiveCofactor

theorem smallest_cofactor_independent :
    IsLeast {y : ℕ | ∃ t b p r k : ℕ, ¬ b.Prime ∧ p.Prime ∧ r.Prime ∧
      total (t:ℤ) = primes (p:ℤ) ∧ total (t:ℤ) = others (b:ℤ) ∧
      ((primes (b:ℤ)).toNat * (others (p:ℤ)).toNat) /
        ((2*t+1).gcd ((2*b+1).gcd (2*p+1)))^4 = r^k*y} 34 :=
  least_primitive_cofactor

theorem only_known_endpoints {t b p r : ℕ} (hb : ¬ b.Prime) (hp : p.Prime)
    (hr : r.Prime) (htp : total (t:ℤ) = primes (p:ℤ))
    (htb : total (t:ℤ) = others (b:ℤ)) :
    ordCompl[r] (primitiveProduct t b p) ≤ 37 ↔
      t=7 ∧ b=9 ∧ p=11 ∧ r=19 :=
  full_cofactor_le_37_iff hb hp hr htp htb

example : IsLeast (cofactorValues ∩ Set.Ioi 34) 38 := next_primitive_cofactor

#print axioms smallest_cofactor_independent
#print axioms only_known_endpoints
