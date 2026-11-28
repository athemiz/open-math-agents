import BaseDaProva

namespace OMA.S_mo_212985.PrimitiveCofactor

open Progress

/-- The common divisor of the three odd endpoint centers. -/
def centerGcd (t b p : ℕ) : ℕ :=
  (2*t+1).gcd ((2*b+1).gcd (2*p+1))

/-- The complementary prefix product, divided by the common fourth power. -/
noncomputable def primitiveProduct (t b p : ℕ) : ℕ :=
  ((primes (b : ℤ)).toNat * (others (p : ℤ)).toNat) / (centerGcd t b p)^4

theorem centerGcd_eq_factors {t b p : ℕ} (bt : t ≤ b) (pt : t ≤ p) :
    centerGcd t b p = ((b-t).gcd (b+t+1)).gcd ((p-t).gcd (p+t+1)) := by
  let c := centerGcd t b p
  let f := ((b-t).gcd (b+t+1)).gcd ((p-t).gcd (p+t+1))
  have ct : c ∣ 2*t+1 := Nat.gcd_dvd_left _ _
  have cb : c ∣ 2*b+1 := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
  have cp : c ∣ 2*p+1 := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
  have oddC : Odd c := Odd.of_dvd_nat (show Odd (2*t+1) from ⟨t,rfl⟩) ct
  have half (x : ℕ) (upper : t ≤ x) (cx : c ∣ 2*x+1) :
      c ∣ x-t ∧ c ∣ x+t+1 := by
    have minus := Nat.dvd_sub cx ct
    have plus := dvd_add cx ct
    rw [show (2*x+1)-(2*t+1) = 2*(x-t) by omega] at minus
    rw [show (2*x+1)+(2*t+1) = 2*(x+t+1) by omega] at plus
    exact ⟨oddC.coprime_two_right.dvd_of_dvd_mul_left minus,
      oddC.coprime_two_right.dvd_of_dvd_mul_left plus⟩
  obtain ⟨cb₁,cb₂⟩ := half b bt cb
  obtain ⟨cp₁,cp₂⟩ := half p pt cp
  have fb₁ : f ∣ b-t := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  have fb₂ : f ∣ b+t+1 := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  have fp₁ : f ∣ p-t := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
  have fp₂ : f ∣ p+t+1 := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
  apply Nat.dvd_antisymm (Nat.dvd_gcd (Nat.dvd_gcd cb₁ cb₂) (Nat.dvd_gcd cp₁ cp₂))
  apply Nat.dvd_gcd
  · simpa only [show (b+t+1)-(b-t)=2*t+1 by omega] using Nat.dvd_sub fb₂ fb₁
  · apply Nat.dvd_gcd
    · simpa only [show (b-t)+(b+t+1)=2*b+1 by omega] using dvd_add fb₁ fb₂
    · simpa only [show (p-t)+(p+t+1)=2*p+1 by omega] using dvd_add fp₁ fp₂

private theorem even_product {a b : ℕ} (odd : Odd (a+b)) : 2 ∣ a*b := by
  obtain ⟨n, hn⟩ := odd
  have : 2 ∣ a ∨ 2 ∣ b := by omega
  rcases this with ha | hb
  · exact dvd_mul_of_dvd_left ha _
  · exact dvd_mul_of_dvd_right hb _

theorem normalized_product_eq {u v g h j d e : ℕ} (hg : 0 < g)
    (low : 2*u = g^2*h*j) (high : 2*v = g^2*d*e)
    (lowerOdd : Odd (h+j)) (upperOdd : Odd (d+e)) :
    h*j*d*e = 4*((u*v)/g^4) := by
  obtain ⟨a,ha⟩ := even_product lowerOdd
  obtain ⟨b,hb⟩ := even_product upperOdd
  have eu : u=g^2*a := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
    calc 2*u = g^2*(h*j) := low.trans (by ring)
         _ = 2*(g^2*a) := by rw [ha]; ring
  have ev : v=g^2*b := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
    calc 2*v = g^2*(d*e) := high.trans (by ring)
         _ = 2*(g^2*b) := by rw [hb]; ring
  rw [show u*v=(a*b)*g^4 by rw [eu,ev]; ring,
    Nat.mul_div_cancel _ (pow_pos hg 4)]
  calc h*j*d*e = (h*j)*(d*e) := by ring
       _ = 4*(a*b) := by rw [ha,hb]; ring

private theorem prefix_mono (lo : ℤ) (pick : ℤ → Prop) [DecidablePred pick]
    (nonneg : 0 ≤ lo) :
    Monotone (fun n : ℤ => ∑ z ∈ (Finset.Icc lo n).filter pick, z) := by
  intro a b hab
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hab)
  · intro z hz _
    exact nonneg.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hz).1).1

theorem endpoints_at_28 {t b p : ℕ} (pp : p.Prime) (val : total (t:ℤ)=28)
    (hitP : total (t:ℤ)=primes (p:ℤ)) (hitC : total (t:ℤ)=others (b:ℤ)) :
    t=7 ∧ b=9 ∧ p=11 := by
  have troot : ((t : ℤ)-7)*(t+8 : ℤ)=0 := by nlinarith only [twice_total t, val]
  have hT : t=7 := by rcases mul_eq_zero.mp troot with q | q <;> omega
  have pm : Monotone primes := prefix_mono 2 _ (by decide)
  have cm : Monotone others := prefix_mono 1 _ (by decide)
  have Hb : b=9 := by
    by_contra bad
    rcases lt_or_gt_of_ne bad with lo | hi
    · have := cm (show (b:ℤ) ≤ 8 by omega)
      rw [show others 8=19 by decide] at this
      omega
    · have := cm (show (10:ℤ) ≤ b by omega)
      rw [show others 10=38 by decide] at this
      omega
  have below : 11 ≤ p := by
    by_contra! bad
    have := pm (show (p:ℤ) ≤ 10 by omega)
    rw [show primes 10=17 by decide] at this
    omega
  have above : p ≤ 12 := by
    by_contra! bad
    have := pm (show (13:ℤ) ≤ p by omega)
    rw [show primes 13=41 by decide] at this
    omega
  have neq : p≠12 := by rintro rfl; exact (by decide : ¬Nat.Prime 12) pp
  exact ⟨hT,Hb,by omega⟩

theorem small_cofactor_646 {r k y : ℕ} (hr : r.Prime) (bound : y≤37)
    (eq : 646=r^k*y) : r=19 ∧ k=1 ∧ y=34 := by
  have ypos : 0<y := by
    by_contra! bad
    have yz : y=0 := by omega
    simp [yz] at eq
  have kpos : 0<k := by
    by_contra! bad
    have kz : k=0 := by omega
    simp [kz] at eq
    omega
  have rd : r∣646 := eq ▸ dvd_mul_of_dvd_left (dvd_pow_self r kpos.ne') _
  have split : r∣2*17 ∨ r∣19 := hr.dvd_mul.mp rd
  have choices : r=2 ∨ r=17 ∨ r=19 := by
    rcases split with left | right
    · rcases hr.dvd_mul.mp left with a | b
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr (by decide)).mp a)
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hr (by decide)).mp b))
    · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hr (by decide)).mp right))
  have cap : k≤9 := by
    by_contra! bad
    have pa := Nat.pow_le_pow_left hr.two_le 10
    have pb : r^10 ≤ r^k := Nat.pow_le_pow_right hr.pos (by omega)
    have pc := Nat.mul_le_mul_left (r^k) ypos
    norm_num at pa
    omega
  rcases choices with rfl | rfl | rfl <;> interval_cases k <;> norm_num at eq ⊢ <;> omega

end OMA.S_mo_212985.PrimitiveCofactor
