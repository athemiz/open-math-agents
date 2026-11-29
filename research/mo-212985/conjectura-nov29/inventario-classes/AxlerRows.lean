import BaseDaProva
import Mathlib.Analysis.Complex.ExponentialBounds

namespace OMA.S_mo_212985.AxlerRows

open Progress

structure Row where
  b : ℕ
  t : ℕ
  j : ℕ
  deriving DecidableEq

def rows : List Row :=
  [⟨145988618630624, 143884847030400, 470⟩,
   ⟨935191505971800, 921111452633124, 497⟩,
   ⟨395459780696164899, 391184841696930368, 584⟩,
   ⟨1228751048920450968, 1215340618986093612, 600⟩,
   ⟨28516257624973619499075, 28271396722041288255000, 745⟩,
   ⟨152978086907322564787200, 151735276270679381280624, 770⟩,
   ⟨502512078779699566687200, 497646632311846544919618, 787⟩,
   ⟨23438497679912074171003200, 23226625748972891633794560, 842⟩,
   ⟨191478489107270936785743375, 190055946708036994535929682, 873⟩,
   ⟨9922557919251935832255612099, 9841658787731009554015070402, 930⟩,
   ⟨338590893955968793230123357360, 335982261771681920826245505625, 980⟩,
   ⟨1395597847822293781431010312721267328, 1387912871756573437135537895071395024, 1200⟩,
   ⟨11770977436420548495330250801098724973766154374, 11716388289935596149995481612532111924054873991, 1530⟩,
   ⟨22450729850607596084515141916952138230412231125, 22343239794117330332216590681392536524642395867, 1539⟩,
   ⟨230051715029624250523721448071950348363040312640624, 229117094057119277360156727093580354687775105500520, 1672⟩,
   ⟨36983247947088520915381107530929165910524921211484220336994128220190983612696665973105163596138253433385728428700997587392946443020644, 36922512553330561372273004081102468420179549444351983212398004390286833420218551287539342714655676493195149217472883693026702955020928, 4437⟩,
   ⟨7134074210285958820421229899499511894971105514777100159717430018369564800552370196119362136062671327925553503711502394772055098825145386419494720, 7123614956328528158665273848403411209669479986268238904676435387981109447204010961529945077817979755448477731343272619994925360390194051922332168, 4811⟩]

private def den : ℕ := 100000000000
private def lo (r : Row) := r.j * 6931471803
private def hi (r : Row) := (r.j+1) * 6931471808
private def need2 (r : Row) := r.b*(r.b+1) - r.t*(r.t+1)
private def num {R} [CommSemiring R] (b w c d : R) :=
  b^2*(40*w^3*d+20*w^2*d^2+20*w*d^3+c*d^4)

private def facts (r : Row) : Prop :=
  905238547 ≤ r.b ∧ r.t*(r.t+1) ≤ r.b*(r.b+1) ∧
  2^r.j ≤ r.b^10 ∧ r.b^10 < 2^(r.j+1) ∧
  (40*need2 r*(hi r)^4 ≤ num r.b (lo r) 12 den ∨
   num r.b (hi r) 53 den ≤ 40*need2 r*(lo r)^4)

private instance (r : Row) : Decidable (facts r) := by unfold facts; infer_instance

private theorem all_facts : rows.all (fun r => decide (facts r)) = true := by
  decide +kernel

private theorem log_bounds {r : Row} (hr : facts r) :
    (lo r : ℝ) ≤ (den : ℝ)*Real.log r.b ∧
    (den : ℝ)*Real.log r.b ≤ (hi r : ℝ) := by
  obtain ⟨hb, _, lower, upper, _⟩ := hr
  have pos : (0 : ℝ) < r.b := by exact_mod_cast (show 0 < r.b by omega)
  have lb : (2:ℝ)^r.j ≤ (r.b:ℝ)^10 := by exact_mod_cast lower
  have ub : (r.b:ℝ)^10 ≤ (2:ℝ)^(r.j+1) := by exact_mod_cast upper.le
  have log_lb := Real.log_le_log (by positivity) lb
  have log_ub := Real.log_le_log (by positivity) ub
  rw [Real.log_pow, Real.log_pow] at log_lb log_ub
  have hj : (0 : ℝ) ≤ r.j := by positivity
  have hj' : (0 : ℝ) ≤ r.j + 1 := by positivity
  have two_lb := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le hj
  have two_ub := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le hj'
  unfold lo hi den
  push_cast at *
  constructor <;> linarith only [two_lb, two_ub, log_lb, log_ub]

/-- Axler's Theorems 1.1 and 1.2, recorded at a single cutoff
after clearing the common positive denominator 80*(log b)^4. -/
def axlerAt (b : ℕ) (p : ℝ) : Prop :=
  let w := Real.log b
  num (b:ℝ) w 12 1 < 80*p*w^4 ∧ 80*p*w^4 < num (b:ℝ) w 53 1

private theorem num_mono {b c d l u : ℝ} (hd : 0 ≤ d)
    (hl : 0 ≤ l) (h : l ≤ u) : num b l c d ≤ num b u c d := by
  unfold num
  gcongr

theorem exclude (r : Row) (hr : r ∈ rows)
    (analytic : axlerAt r.b (primes (r.b : ℤ) : ℝ)) :
    others (r.b : ℤ) ≠ total (r.t : ℤ) := by
  intro hit
  have hf : facts r := of_decide_eq_true ((List.all_eq_true.mp all_facts) r hr)
  obtain ⟨logLo, logHi⟩ := log_bounds hf
  obtain ⟨_, order, _, _, side⟩ := hf
  have z := partition (r.b : ℤ)
  rw [hit] at z
  have massZ : (need2 r : ℤ) = 2*primes (r.b : ℤ) := by
    unfold need2
    rw [Nat.cast_sub order]
    push_cast
    linarith only [twice_total r.b, twice_total r.t, z]
  have mass : (need2 r : ℝ) = 2*(primes (r.b : ℤ) : ℝ) := by exact_mod_cast massZ
  let w := (den:ℝ)*Real.log r.b
  have denPos : (0:ℝ) < den := by norm_num [den]
  have denPow : (0:ℝ) < (den:ℝ)^4 := by positivity
  obtain ⟨A, B⟩ := analytic
  have A' : num (r.b:ℝ) w 12 den < 40*(need2 r:ℝ)*w^4 := by
    calc
      _ = num (r.b:ℝ) (Real.log r.b) 12 1*(den:ℝ)^4 := by dsimp [w,num]; ring
      _ < (80*(primes (r.b:ℤ):ℝ)*(Real.log r.b)^4)*(den:ℝ)^4 :=
        mul_lt_mul_of_pos_right A denPow
      _ = _ := by rw [mass]; dsimp [w]; ring
  have B' : 40*(need2 r:ℝ)*w^4 < num (r.b:ℝ) w 53 den := by
    calc
      _ = (80*(primes (r.b:ℤ):ℝ)*(Real.log r.b)^4)*(den:ℝ)^4 := by rw [mass]; dsimp [w]; ring
      _ < num (r.b:ℝ) (Real.log r.b) 53 1*(den:ℝ)^4 := mul_lt_mul_of_pos_right B denPow
      _ = _ := by dsimp [w,num]; ring
  change (lo r:ℝ) ≤ w at logLo
  change w ≤ (hi r:ℝ) at logHi
  have nonneg : 0 ≤ w := (Nat.cast_nonneg _).trans logLo
  rcases side with small | large
  · have cap : 40*(need2 r:ℝ)*(hi r:ℝ)^4 ≤ num (r.b:ℝ) (lo r:ℝ) 12 den := by
      unfold num at *
      exact_mod_cast small
    have left : num (r.b:ℝ) (lo r:ℝ) 12 den ≤ num (r.b:ℝ) w 12 den := by
      exact num_mono denPos.le (Nat.cast_nonneg _) logLo
    have right : 40*(need2 r:ℝ)*w^4 ≤ 40*(need2 r:ℝ)*(hi r:ℝ)^4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nonneg logHi 4) (by positivity)
    exact (not_le_of_gt A') (right.trans (cap.trans left))
  · have cap : num (r.b:ℝ) (hi r:ℝ) 53 den ≤ 40*(need2 r:ℝ)*(lo r:ℝ)^4 := by
      unfold num at *
      exact_mod_cast large
    have left : num (r.b:ℝ) w 53 den ≤ num (r.b:ℝ) (hi r:ℝ) 53 den := by
      exact num_mono denPos.le nonneg logHi
    have right : 40*(need2 r:ℝ)*(lo r:ℝ)^4 ≤ 40*(need2 r:ℝ)*w^4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) logLo 4) (by positivity)
    exact (not_le_of_gt B') (left.trans (cap.trans right))

#print axioms exclude

end OMA.S_mo_212985.AxlerRows

