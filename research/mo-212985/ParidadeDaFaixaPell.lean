import Mathlib.Tactic

namespace OMA.S_mo_212985.PellStrip

/-- The positive branch of x²−8h²=1 selects one of the two possible
odd residue classes of x modulo four. -/
theorem positive_branch (height : ℕ) (x : ℤ) (xpos : 0≤x)
    (eq : x*x=8*(height:ℤ)*(height:ℤ)+1) :
    ∃ k : ℤ, x=2*(height:ℤ)+1+4*k := by
  induction height using Nat.strong_induction_on generalizing x with
  | h height ih =>
    by_cases zero : height=0
    · subst height
      norm_num at eq ⊢
      exact ⟨0,by nlinarith⟩
    let h : ℤ := height
    have hp : 1≤h := by dsimp [h]; omega
    change x*x=8*h*h+1 at eq
    have lo : 2*h<x := by
      by_contra! bad
      have sq := mul_self_le_mul_self xpos bad
      nlinarith [sq_nonneg h]
    have hi : x≤3*h := by
      by_contra! bad
      have sq := mul_self_le_mul_self (show 0≤3*h+1 by omega) (show 3*h+1≤x by omega)
      nlinarith [sq_nonneg h]
    have x'pos : 0≤3*x-8*h := by
      by_contra! bad
      have sq := mul_self_le_mul_self (show 0≤3*x by omega) (show 3*x≤8*h by omega)
      nlinarith [sq_nonneg h]
    let nextH := (3*h-x).toNat
    have nextCast : (nextH:ℤ)=3*h-x := Int.toNat_of_nonneg (by omega)
    have smaller : nextH<height := by
      dsimp only [h] at lo nextCast
      omega
    have nextEq : (3*x-8*h)*(3*x-8*h)=8*(nextH:ℤ)*(nextH:ℤ)+1 := by
      rw [nextCast]
      nlinarith only [eq]
    obtain ⟨k,hk⟩ := ih nextH smaller (3*x-8*h) x'pos nextEq
    rw [nextCast] at hk
    refine ⟨k-(x-3*h),?_⟩
    change x=2*h+1+4*(k-(x-3*h))
    linarith

/-- If the local quadratic correction vanishes, its offset is even. -/
theorem even_offset {h a : ℕ}
    (zero : (a:ℤ)*(a:ℤ)+(2*(h:ℤ)+1)*(a:ℤ)-(h:ℤ)*((h:ℤ)-1)=0) :
    Even a := by
  let x : ℤ := 2*(a:ℤ)+2*(h:ℤ)+1
  have pos : 0≤x := by dsimp [x]; positivity
  have eq : x*x=8*(h:ℤ)*(h:ℤ)+1 := by dsimp [x]; nlinarith only [zero]
  obtain ⟨k,hk⟩ := positive_branch h x pos eq
  dsimp [x] at hk
  exact ⟨k.toNat,by omega⟩

theorem odd_index_excludes_prime {h a t r : ℕ} (odd : Odd t)
    (root : (a:ℤ)*(a:ℤ)+(2*(h:ℤ)+1)*(a:ℤ)-(h:ℤ)*((h:ℤ)-1)=0)
    (cut : r=t+1+a) (above : 2<r) : ¬r.Prime := by
  obtain ⟨u,hu⟩ := odd
  obtain ⟨v,hv⟩ := even_offset root
  apply Nat.not_prime_of_dvd_of_lt (m:=2) _ (by decide) above
  exact ⟨u+v+1,by omega⟩

/-- At genuine lower cutoffs 2S=2t(t+1)−B(B+1). A small value of
the signed quadratic correction excludes all prime divisors when t is odd. -/
theorem odd_strip_avoids_difference {r a l t B h : ℕ} {S : ℤ}
    (prime : r.Prime) (above : 2<r) (odd : Odd t)
    (rpos : r=t+1+a) (Bpos : B=r+l) (gap : h=a+l+1)
    (diff : 2*S=2*(t:ℤ)*((t:ℤ)+1)-(B:ℤ)*((B:ℤ)+1))
    (small : |(a:ℤ)*(a:ℤ)+(2*(h:ℤ)+1)*(a:ℤ)-(h:ℤ)*((h:ℤ)-1)| < (r:ℤ)) :
    ¬(r:ℤ) ∣ S := by
  rintro ⟨k,hk⟩
  let f : ℤ := (a:ℤ)*(a:ℤ)+(2*(h:ℤ)+1)*(a:ℤ)-(h:ℤ)*((h:ℤ)-1)
  have rt : (t:ℤ)=(r:ℤ)-1-(a:ℤ) := by omega
  have bb : (B:ℤ)=(r:ℤ)+(l:ℤ) := by omega
  have hh : (h:ℤ)=(a:ℤ)+(l:ℤ)+1 := by omega
  have identity : f=2*S-(r:ℤ)*((r:ℤ)-4*(a:ℤ)-2*(l:ℤ)-3) := by
    dsimp [f]
    rw [diff,rt,bb,hh]
    ring
  have dvd : (r:ℤ) ∣ f := by
    refine ⟨2*k-((r:ℤ)-4*(a:ℤ)-2*(l:ℤ)-3),?_⟩
    rw [identity,hk]
    ring
  have root := Int.eq_zero_of_abs_lt_dvd dvd small
  exact odd_index_excludes_prime odd root rpos above prime

#print axioms positive_branch
#print axioms even_offset
#print axioms odd_index_excludes_prime
#print axioms odd_strip_avoids_difference

end OMA.S_mo_212985.PellStrip
