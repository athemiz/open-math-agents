import UnicidadePeloCorteInferior
import FaixaInferiorParte1
import FaixaInferiorParte2
import FaixaInferiorParte3
import FaixaInferiorParte4
import FaixaInferiorParte5
import FaixaInferiorParte6
import FaixaInferiorParte7
import FaixaInferiorParte8
import FaixaInferiorParte9
import FaixaInferiorParte10
import FaixaInferiorParte11
import FaixaInferiorParte12

namespace OMA.S_mo_212985.LowerFactors.Range

open Progress

theorem checked : State 16515072 41577290 50757958012908 :=
  part12 (part11 (part10 (part9 (part8 (part7 (part6 (part5 (part4 (part3
    (part2 (part1 initial)))))))))))

theorem endpoint : others (41577290:ℤ)=813577584647787 := by
  have ps := checked.known
  have tri := twice_total 41577290
  have eq := partition (41577290:ℤ)
  norm_num at tri ps
  linarith

theorem next_endpoint :
    others (41577291:ℤ)=813577626225078 ∧ total (40338012:ℤ)=813577626225078 := by
  have ps : primes (41577291:ℤ)=50757958012908 := by
    have same : primes (((41577290:ℕ)+1:ℕ):ℤ)=primes ((41577290:ℕ):ℤ) := by
      have composite : ¬Nat.Prime (41577290+1) :=
        Nat.not_prime_mul (a:=3) (b:=13859097) (by decide) (by decide)
      rw [TerminalPrimePower.primes_eq_sum_primesLE, TerminalPrimePower.primes_eq_sum_primesLE,
        Nat.primesLE_succ, if_neg composite]
    exact same.trans checked.known
  have sum := partition (41577291:ℤ)
  have tri := twice_total 41577291
  have nextTri := twice_total 40338012
  norm_num at tri nextTri
  constructor <;> linarith

theorem certified_interval :
    (integerSums ∩ nonprimeSums ∩ primeSums) ∩ Set.Iic (813577626225077:ℤ) = {28} := by
  ext x
  constructor
  · rintro ⟨hit,limit⟩
    apply Set.mem_singleton_iff.mpr
    apply closed checked x hit
    obtain ⟨b,_,hx⟩ := hit.1.2
    change x=others b at hx
    have below : b≤41577290 := by
      by_contra! past
      have lower := nonprimePrefixMonotone (show (41577291:ℤ)≤b by omega)
      rw [next_endpoint.1,←hx] at lower
      change x≤813577626225077 at limit
      omega
    rw [hx]
    exact nonprimePrefixMonotone below
  · intro one
    obtain rfl := Set.mem_singleton_iff.mp one
    exact ⟨witness,by decide⟩

#print axioms checked
#print axioms next_endpoint
#print axioms certified_interval

end OMA.S_mo_212985.LowerFactors.Range
