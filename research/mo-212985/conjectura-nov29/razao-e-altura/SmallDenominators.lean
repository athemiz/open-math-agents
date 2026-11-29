import Mathlib

namespace OMA.S_mo_212985.SmallDenominators

def rays : List (ℕ × ℕ) :=
  [(46,9), (41,8), (36,7), (31,6), (26,5), (47,9), (21,4), (37,7), (53,10), (16,3), (43,8), (27,5), (38,7), (49,9), (11,2), (50,9), (39,7), (28,5), (45,8), (17,3), (57,10), (40,7), (23,4), (52,9), (29,5), (35,6), (41,7), (47,8), (53,9), (59,10), (6,1)]

/-- Every reduced direction between the prior two-way frontier and six
whose denominator is at most ten occurs in the exact bracket table. -/
theorem exhaust_directions {a b : ℕ} (den : 0<b ∧ b≤10)
    (lo : 508175602622*b<99625495641*a) (hi : a≤6*b)
    (reduced : a.Coprime b) : (a,b) ∈ rays := by
  have table : ∀ n : Fin 61, ∀ d : Fin 11, 0<d.val →
      508175602622*d.val<99625495641*n.val → n.val≤6*d.val →
      n.val.Coprime d.val → (n.val,d.val) ∈ rays := by decide +kernel
  exact table ⟨a,by omega⟩ ⟨b,by omega⟩ den.1 lo hi reduced

/-- A monotone quantity crossing from strictly negative to strictly positive
on adjacent natural indices cannot vanish in the monotone range. -/
theorem excludes_zero {F : ℕ → ℝ} {g g₀ start : ℕ} (h : MonotoneOn F (Set.Ici start))
    (hg : start≤g) (hc : start≤g₀) (neg : F g₀<0) (pos : 0<F (g₀+1)) :
    F g≠0 := by
  by_cases left : g≤g₀
  · exact ne_of_lt ((h hg hc left).trans_lt neg)
  · exact ne_of_gt (pos.trans_le (h (by change start≤g₀+1; omega) hg (by omega)))

#print axioms exhaust_directions
#print axioms excludes_zero

end OMA.S_mo_212985.SmallDenominators
