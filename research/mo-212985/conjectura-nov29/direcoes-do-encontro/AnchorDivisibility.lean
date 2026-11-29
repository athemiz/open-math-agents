import Mathlib.Tactic

namespace MO212985.AnchorDivisibility

/-- Integer area from the empty triple and the ranks at 28. -/
theorem two_scales (i d g h k n u v : ℤ)
    (hi : g*k=i) (hd : g*n=d)
    (hk : h*u=i-5) (hn : h*v=d-2) :
    g*h ∣ 2*i-5*d := by
  refine ⟨n*u-k*v, ?_⟩
  calc
    2*i-5*d = d*(i-5)-i*(d-2) := by ring
    _ = (g*n)*(h*u)-(g*k)*(h*v) := by rw [hd, hk, hi, hn]
    _ = g*h*(n*u-k*v) := by ring

private def volume (a b c d e f x y z : ℤ) : ℤ :=
  (a*e-b*d)*z+(b*f-c*e)*x+(c*d-a*f)*y

/-- The odd centered direction gives a third divisor of the rank determinant. -/
theorem three_scales (i j d g h s a b c u v w x y z : ℤ)
    (ha : g*a=i) (hb : g*b=j) (hc : g*c=d)
    (hu : h*u=i-5) (hv : h*v=j-5) (hw : h*w=d-2)
    (hx : s*x=2*i) (hy : s*y=2*j) (hz : s*z=2*d+1) :
    g*h*s ∣ 5*(j-i) := by
  refine ⟨volume a b c u v w x y z, ?_⟩
  calc
    5*(j-i) = volume i j d (i-5) (j-5) (d-2) (2*i) (2*j) (2*d+1) := by
      unfold volume
      ring
    _ = volume (g*a) (g*b) (g*c) (h*u) (h*v) (h*w) (s*x) (s*y) (s*z) := by
      rw [ha, hb, hc, hu, hv, hw, hx, hy, hz]
    _ = g*h*s*volume a b c u v w x y z := by unfold volume; ring

theorem integral_frontier :
    (25*47700000000000 : ℤ)^2 > 207^2*32^3*178000^4 ∧
    (47700000000000 : ℤ)^2 > 20*32^3*15000000^3 := by
  norm_num

/-- Clearing the three rank multiplicities preserves the primitive defect. -/
theorem scaled_defect (g k j n : ℤ) :
    2*(g*n)*(g*j)-(g*k)^2 = g^2*(2*n*j-k^2) := by ring

/-- Clearing the square roots of two values with the same squarefree part. -/
theorem common_squareclass (v x y : ℤ) :
    v*(y-x)^2*(2*v*(x^2+y^2)-v*(y-x)^2)=(v*y^2-v*x^2)^2 := by ring

/-- A repeated square class in the defect progression implies a congruence
at the original nonprime rank. -/
theorem squareclass_rank_congruence (H i j r s q : ℤ)
    (he : q*(4*H+2*(r+s)*j-q)=(s-r)^2*j^2) (hd : j ∣ H+i^2) :
    j ∣ q*(q+4*i^2) := by
  obtain ⟨u, hu⟩ := hd
  refine ⟨q*(4*u+2*(r+s))-(s-r)^2*j, ?_⟩
  linear_combination 4*q*hu-he

#print axioms two_scales
#print axioms three_scales
#print axioms integral_frontier
#print axioms scaled_defect
#print axioms common_squareclass
#print axioms squareclass_rank_congruence

end MO212985.AnchorDivisibility
