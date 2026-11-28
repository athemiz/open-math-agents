import CasoEliptico967

namespace OMA.S_mo_212985.Prime967
open OMA.S_mo_212985.FourSquareDescent

/-- A common translate of three offsets with rational unit roots at two. -/
def UnitTriple (a b c : ℚ) : Prop :=
  ∃ z x y w : ℚ, OddRatio x ∧ OddRatio y ∧ OddRatio w ∧
    x^2=z+a ∧ y^2=z+b ∧ w^2=z+c

private theorem triple_from_integers (a b c x y w d : ℤ) (hd : d ≠ 0)
    (ox : Odd x) (oy : Odd y) (ow : Odd w) (od : Odd d)
    (h₁ : y^2-x^2=(b-a)*d^2) (h₂ : w^2-x^2=(c-a)*d^2) :
    UnitTriple a b c := by
  have h₁' : (y:ℚ)^2-(x:ℚ)^2=((b:ℚ)-a)*(d:ℚ)^2 := by exact_mod_cast h₁
  have h₂' : (w:ℚ)^2-(x:ℚ)^2=((c:ℚ)-a)*(d:ℚ)^2 := by exact_mod_cast h₂
  have nz : (d:ℚ)≠0 := by exact_mod_cast hd
  refine ⟨((x:ℚ)/d)^2-a,(x:ℚ)/d,(y:ℚ)/d,(w:ℚ)/d,⟨x,d,ox,od,rfl⟩,
    ⟨y,d,oy,od,rfl⟩,⟨w,d,ow,od,rfl⟩,by ring,?_,?_⟩
  · field_simp [nz]
    linarith only [h₁']
  · field_simp [nz]
    linarith only [h₂']

theorem omit_0 : UnitTriple 569664 687240 3744224 := by
  apply triple_from_integers 569664 687240 3744224 8009579759191 8107661821691 10336121490809 3666745875 <;> decide

theorem omit_1 : UnitTriple 0 687240 3744224 := by
  apply triple_from_integers 0 687240 3744224 1 829 1935 1 <;> decide

theorem omit_2 : UnitTriple 0 569664 3744224 := by
  apply triple_from_integers 0 569664 3744224 22119373041511929135301106989139486256171021254772033434527561708397659481981096211520047979100369234031844925354857334215453654388667246628334721551 29439862190125225342847419430884419701473041973108703441401886269186131493098972931546884430262330236084544764383940466912953742920145805790039002001 54498205973834331528718662471350873573627493711213353667637641224691586204135490598269201785760468768799577686397082587613896707645429560784111820001 25740317324700856190304605281035926536564783087431461314945080370553301421177044479450446077042650591008044369726813418826367085349827829524140285 <;> decide

theorem omit_3 : UnitTriple 0 569664 687240 := by
  apply triple_from_integers 0 569664 687240 89295060707740997410594960266101881 89972337923245447122356972076557081 90111491050875749580561089485034869 14599046891786464809734067736085 <;> decide

/-- Each of the four triples has a rational unit translate while the full
quadruple has none. -/
theorem every_triple_but_not_four :
    UnitTriple 569664 687240 3744224 ∧ UnitTriple 0 687240 3744224 ∧
    UnitTriple 0 569664 3744224 ∧ UnitTriple 0 569664 687240 ∧
    ¬ ∃ z r₀ r₁ r₂ r₃ : ℚ, OddRatio r₀ ∧ OddRatio r₁ ∧ OddRatio r₂ ∧ OddRatio r₃ ∧
      r₀^2=z ∧ r₁^2=z+569664 ∧ r₂^2=z+687240 ∧ r₃^2=z+3744224 :=
  ⟨omit_0,omit_1,omit_2,omit_3,no_four_odd_rational_squares_967⟩

end OMA.S_mo_212985.Prime967

#print axioms OMA.S_mo_212985.Prime967.every_triple_but_not_four
