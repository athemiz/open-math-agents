import ListasDoQuarto

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace OMA.S_mo_212985.FourthRough


theorem add_composite_level {k : ℕ} {xs : List ℕ}
    (before : RoughRecursion.descending k = xs) (h : ¬(8+k).Prime) :
    RoughRecursion.descending (k+1) = xs := by
  simpa only [RoughRecursion.descending, if_neg h] using before

theorem add_prime_level {k : ℕ} {xs : List ℕ}
    (before : RoughRecursion.descending k = xs) (h : (8+k).Prime) :
    RoughRecursion.descending (k+1) = (8+k) :: xs := by
  simp only [RoughRecursion.descending, if_pos h, before]

end OMA.S_mo_212985.FourthRough
