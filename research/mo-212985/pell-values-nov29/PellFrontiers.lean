import PellCandidateTable

namespace OMA.S_mo_212985.PellCandidates

theorem seven_two_endpoints :
    orbit .seven 13 = (7857107443850071695, 1049950146641362202) ∧
    (7 : ℤ) * (orbit .seven 13).2^2 = 7716767173025525941682359207080021628 ∧
    orbit .seven 14 = (235451028081583642049, 31463467087320576420) ∧
    (7 : ℤ) * (orbit .seven 14).2^2 = 6929648328084336097937255424247420114800 := by decide

theorem seven_exhaustion (t y : ℤ) (ht : 0 < t) (hy : 0 < y)
    (heq : t*(t+1) = 2 * 7 * y^2) (hbound : 7 * y^2 < 6929648328084336097937255424247420114800) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ 13 ∧ orbit .seven n = (2*t+1,y) := by
  apply covers_before .seven 13 t y ht hy heq
  change 7 * y^2 < 7 * (orbit .seven 14).2^2
  simpa only [seven_two_endpoints.2.2.2] using hbound

#print axioms seven_exhaustion

theorem square_two_endpoints :
    orbit .square 24 = (1180872205318713601, 417501372047787720) ∧
    (1 : ℤ) * (orbit .square 24).2^2 = 174307395661785261331787346182798400 ∧
    orbit .square 25 = (6882627592338442563, 2433376321462076761) ∧
    (1 : ℤ) * (orbit .square 25).2^2 = 5921320321852308338617067495056251121 := by decide

theorem square_exhaustion (t y : ℤ) (ht : 0 < t) (hy : 0 < y)
    (heq : t*(t+1) = 2 * 1 * y^2) (hbound : 1 * y^2 < 5921320321852308338617067495056251121) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ 24 ∧ orbit .square n = (2*t+1,y) := by
  apply covers_before .square 24 t y ht hy heq
  change 1 * y^2 < 1 * (orbit .square 25).2^2
  simpa only [square_two_endpoints.2.2.2] using hbound

#print axioms square_exhaustion

end OMA.S_mo_212985.PellCandidates

