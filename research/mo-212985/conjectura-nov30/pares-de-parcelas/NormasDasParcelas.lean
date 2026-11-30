import Mathlib

namespace MO212985.PrimeSummandNorms

def normForm (D a b : ℤ) : ℤ := a^2-D*b^2

/-- For any integral discriminant, an inert divisor of a norm divides it twice. -/
theorem inert_square_divides {q : ℕ} (prime : q.Prime) {D a b : ℤ}
    (inert : ¬ ∃ z : ZMod q, z^2 = (D : ZMod q))
    (hd : (q : ℤ) ∣ normForm D a b) : (q : ℤ)^2 ∣ normForm D a b := by
  let _ : Fact q.Prime := ⟨prime⟩
  have hzero := (ZMod.intCast_zmod_eq_zero_iff_dvd (normForm D a b) q).mpr hd
  have heq : (a : ZMod q)^2 = (D : ZMod q)*(b : ZMod q)^2 := by
    apply sub_eq_zero.mp
    simpa [normForm] using hzero
  have hb : (b : ZMod q) = 0 := by
    by_contra h
    apply inert
    use (a : ZMod q)/(b : ZMod q)
    rwa [div_pow, div_eq_iff (pow_ne_zero 2 h)]
  have ha : (a : ZMod q) = 0 := by
    apply sq_eq_zero_iff.mp
    simpa [hb] using heq
  obtain ⟨u, hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a q).mp ha
  obtain ⟨v, hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd b q).mp hb
  exact ⟨u^2-D*v^2, by rw [hu,hv]; unfold normForm; ring⟩

theorem one_summand_identity (x y R : ℤ) :
    R*(x^2+(y^2-x^2)*R) = normForm (R*(R-1)) (R*y) x := by
  unfold normForm
  ring

theorem two_summand_identity (x y d R : ℤ) :
    y^2+d*x^2*R^2 = normForm (-d) y (R*x) := by
  unfold normForm
  ring

/-- A prime divisor with exponent one rejects the marked square at every height. -/
theorem reject_square {q : ℕ} (prime : q.Prime) {d R X y : ℤ}
    (inert : ¬ ∃ z : ZMod q, z^2 = ((-d : ℤ) : ZMod q))
    (divides : (q:ℤ) ∣ y^2+d*X*R^2) (single : ¬(q:ℤ)^2 ∣ y^2+d*X*R^2) :
    ¬∃ x : ℤ, X=x^2 := by
  rintro ⟨x,rfl⟩
  rw [two_summand_identity] at divides single
  exact single (inert_square_divides prime inert divides)

structure Row where
  B : ℤ
  S : ℤ
  R : ℤ
  q : ℕ
  deriving DecidableEq

def rows : List Row := [
  ⟨414,71208,431,11⟩, ⟨423,74139,457,31⟩,
  ⟨142511,9260197734,142529,11⟩, ⟨164637,12374540078,164683,13⟩,
  ⟨4031808,7574780746329,4031879,11⟩, ⟨4878612,11101148723618,4878617,11⟩,
  ⟨14793444,102581905748236,14793511,11⟩, ⟨83961758,3325997869054417,83961853,11⟩,
  ⟨77569266495,2886018916559052244845,77569266517,19⟩,
  ⟨310800308114,46437379006448216748610,310800308201,13⟩,
  ⟨499848655087,120197329614203475099994,499848655217,37⟩]

def Row.value (r : Row) := (2*r.B+1)^2+5*(8*r.S+1)*r.R^2
def Row.Checks (r : Row) : Prop :=
  r.q ∈ ([11,13,19,31,37] : List ℕ) ∧ r.q.Prime ∧
  (r.q:ℤ) ∣ r.value ∧ ¬(r.q:ℤ)^2 ∣ r.value ∧ r.B < r.R ∧ r.R ≤ 2*r.B
instance (r : Row) : Decidable r.Checks := by unfold Row.Checks; infer_instance

private theorem table : rows.all (fun r => decide r.Checks) = true := by decide

private theorem inert_five {q : ℕ} (member : q ∈ ([11,13,19,31,37] : List ℕ)) :
    ¬ ∃ z : ZMod q, z^2 = ((-5 : ℤ) : ZMod q) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl <;> decide

theorem exclude_archived (r : Row) (mem : r ∈ rows) (t : ℤ) : t*(t+1) ≠ 2*r.S := by
  obtain ⟨qs, prime, hd, hs, _, _⟩ := of_decide_eq_true (List.all_eq_true.mp table r mem)
  intro ht
  apply reject_square (d:=5) prime (inert_five qs) (X:=8*r.S+1)
    (y:=2*r.B+1) (R:=r.R) hd hs
  exact ⟨2*t+1, by nlinarith⟩

#print axioms one_summand_identity
#print axioms reject_square
#print axioms exclude_archived

end MO212985.PrimeSummandNorms
