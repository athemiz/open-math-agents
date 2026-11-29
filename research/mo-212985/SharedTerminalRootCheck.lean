import SharedTerminalRoot

namespace OMA.S_mo_212985

example :
    (∃ x u : ℤ, x ^ 2 - 111097 * u ^ 2 = 8 * 401) ∧
    (∃ x v : ℤ, x ^ 2 - 112801 * v ^ 2 = 8 * 188) ∧
    ¬∃ x u v : ℤ, x ^ 2 - 111097 * u ^ 2 = 8 * 401 ∧
      x ^ 2 - 112801 * v ^ 2 = 8 * 188 := by
  refine ⟨SharedTerminalRoot.separate_integral_solutions.1,
    SharedTerminalRoot.separate_integral_solutions.2, ?_⟩
  rintro ⟨x, u, v, both⟩
  exact SharedTerminalRoot.no_shared_integral_root x u v both

#print axioms SharedTerminalRoot.same_root_at_triangular_target
#print axioms SharedTerminalRoot.equal_steps_mod_nine
#print axioms SharedTerminalRoot.no_shared_integral_root

end OMA.S_mo_212985
