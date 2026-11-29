import BaseDaProva

namespace OMA.S_mo_212985.CatalogSquares

open Progress

/-- The thirteen positive prime/nonprime coincidences from the two-stream search. -/
def values : List ℕ :=
  [5, 28, 71208, 74139, 9260197734, 12374540078, 7574780746329,
   11101148723618, 102581905748236, 3325997869054417,
   2886018916559052244845, 46437379006448216748610, 120197329614203475099994]

/-- A literal finite certificate for the triangular part of the catalog,
using the triangular sum in the original formalization. -/
theorem unique_triangle {y : ℕ} (in_catalog : y ∈ values) :
    (∃ t : ℕ, total (t : ℤ) = (y : ℤ)) ↔ y=28 := by
  have table : values.all (fun a => decide (a=28 ∨
      (8*a+1).sqrt^2 ≠ 8*a+1)) = true := by decide +kernel
  constructor
  · rintro ⟨t, eq⟩
    have sq : 8*y+1=(2*t+1)^2 := by
      have overZ : 8*(y : ℤ)+1=(2*(t : ℤ)+1)^2 := by
        nlinarith only [twice_total t, eq]
      exact_mod_cast overZ
    have check := of_decide_eq_true (List.all_eq_true.mp table y in_catalog)
    rcases check with h | impossible
    · exact h
    · simp [sq] at impossible
  · rintro rfl
    exact ⟨7,by have := twice_total 7; norm_num at this ⊢; omega⟩

#print axioms unique_triangle

end OMA.S_mo_212985.CatalogSquares
