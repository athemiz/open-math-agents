import FourthComputeSemiprimes

namespace FourthSemiprimePart3

open OMA.S_mo_212985.FourthMeissel
open Lean Elab Tactic
set_option maxHeartbeats 0
set_option maxRecDepth 160000

local elab "kernel_rfl" : tactic => do
  let goal ← getMainGoal
  match ← goal.getType with
  | .app (.app (.app (.const ``Eq us) α) _) rhs =>
    goal.assign (mkApp2 (mkConst ``Eq.refl us) α rhs)
    replaceMainGoal []
  | _ => throwError "expected equality"

run_cmd do IO.println s!"semiprime part start {← IO.monoMsNow}"

private theorem c19024 : computed 18768 19024 = 82118161506755 := by kernel_rfl

private theorem c19280 : computed 19024 19280 = 100779127270553 := by kernel_rfl

private theorem c19536 : computed 19280 19536 = 115105913874888 := by kernel_rfl

private theorem c19792 : computed 19536 19792 = 93884707789574 := by kernel_rfl

private theorem c20048 : computed 19792 20048 = 107605536296693 := by kernel_rfl

private theorem c20304 : computed 20048 20304 = 98188166461337 := by kernel_rfl

private theorem c20560 : computed 20304 20560 = 100313319885758 := by kernel_rfl

private theorem c20816 : computed 20560 20816 = 87443636656854 := by kernel_rfl

private theorem c21072 : computed 20816 21072 = 93376531012262 := by kernel_rfl

private theorem c21328 : computed 21072 21328 = 88154846586360 := by kernel_rfl

private theorem c21584 : computed 21328 21584 = 93572515370997 := by kernel_rfl

private theorem c21840 : computed 21584 21840 = 92124376280974 := by kernel_rfl

private theorem c22096 : computed 21840 22096 = 93773043615441 := by kernel_rfl

private theorem c22352 : computed 22096 22352 = 82388397421884 := by kernel_rfl

private theorem c22608 : computed 22352 22608 = 71353702236451 := by kernel_rfl

private theorem c22864 : computed 22608 22864 = 92207548692891 := by kernel_rfl

private theorem c23120 : computed 22864 23120 = 87284594384223 := by kernel_rfl

private theorem c23376 : computed 23120 23376 = 76387899777380 := by kernel_rfl

private theorem c23632 : computed 23376 23632 = 71832089407729 := by kernel_rfl

private theorem c23888 : computed 23632 23888 = 79148892458630 := by kernel_rfl

private theorem c24144 : computed 23888 24144 = 88958035769685 := by kernel_rfl

private theorem c24400 : computed 24144 24400 = 56239286559947 := by kernel_rfl

private theorem c24656 : computed 24400 24656 = 58066364381971 := by kernel_rfl

private theorem c24912 : computed 24656 24912 = 62244247686853 := by kernel_rfl

private theorem c25168 : computed 24912 25168 = 66290865942961 := by kernel_rfl

private theorem c25424 : computed 25168 25424 = 67466739493245 := by kernel_rfl

private theorem c25680 : computed 25424 25680 = 65933822955471 := by kernel_rfl

private theorem c25936 : computed 25680 25936 = 59623550362553 := by kernel_rfl

private theorem c26192 : computed 25936 26192 = 63067923280947 := by kernel_rfl

private theorem c26448 : computed 26192 26448 = 61514026771510 := by kernel_rfl

private theorem c26704 : computed 26448 26704 = 55554294249254 := by kernel_rfl

private theorem c26960 : computed 26704 26960 = 65543103285131 := by kernel_rfl

private theorem c27216 : computed 26960 27216 = 48441441482795 := by kernel_rfl

private theorem c27472 : computed 27216 27472 = 45063839967008 := by kernel_rfl

private theorem c27728 : computed 27472 27728 = 43950756261597 := by kernel_rfl

theorem checked : computed 18768 27728 = 2715001305438562 := by
  have p19024 := c19024
  have p19280 : computed 18768 19280 = 182897288777308 :=
    computed_join (b := 19024) (by decide) (by decide) p19024 c19280 (by decide)
  have p19536 : computed 18768 19536 = 298003202652196 :=
    computed_join (b := 19280) (by decide) (by decide) p19280 c19536 (by decide)
  have p19792 : computed 18768 19792 = 391887910441770 :=
    computed_join (b := 19536) (by decide) (by decide) p19536 c19792 (by decide)
  have p20048 : computed 18768 20048 = 499493446738463 :=
    computed_join (b := 19792) (by decide) (by decide) p19792 c20048 (by decide)
  have p20304 : computed 18768 20304 = 597681613199800 :=
    computed_join (b := 20048) (by decide) (by decide) p20048 c20304 (by decide)
  have p20560 : computed 18768 20560 = 697994933085558 :=
    computed_join (b := 20304) (by decide) (by decide) p20304 c20560 (by decide)
  have p20816 : computed 18768 20816 = 785438569742412 :=
    computed_join (b := 20560) (by decide) (by decide) p20560 c20816 (by decide)
  have p21072 : computed 18768 21072 = 878815100754674 :=
    computed_join (b := 20816) (by decide) (by decide) p20816 c21072 (by decide)
  have p21328 : computed 18768 21328 = 966969947341034 :=
    computed_join (b := 21072) (by decide) (by decide) p21072 c21328 (by decide)
  have p21584 : computed 18768 21584 = 1060542462712031 :=
    computed_join (b := 21328) (by decide) (by decide) p21328 c21584 (by decide)
  have p21840 : computed 18768 21840 = 1152666838993005 :=
    computed_join (b := 21584) (by decide) (by decide) p21584 c21840 (by decide)
  have p22096 : computed 18768 22096 = 1246439882608446 :=
    computed_join (b := 21840) (by decide) (by decide) p21840 c22096 (by decide)
  have p22352 : computed 18768 22352 = 1328828280030330 :=
    computed_join (b := 22096) (by decide) (by decide) p22096 c22352 (by decide)
  have p22608 : computed 18768 22608 = 1400181982266781 :=
    computed_join (b := 22352) (by decide) (by decide) p22352 c22608 (by decide)
  have p22864 : computed 18768 22864 = 1492389530959672 :=
    computed_join (b := 22608) (by decide) (by decide) p22608 c22864 (by decide)
  have p23120 : computed 18768 23120 = 1579674125343895 :=
    computed_join (b := 22864) (by decide) (by decide) p22864 c23120 (by decide)
  have p23376 : computed 18768 23376 = 1656062025121275 :=
    computed_join (b := 23120) (by decide) (by decide) p23120 c23376 (by decide)
  have p23632 : computed 18768 23632 = 1727894114529004 :=
    computed_join (b := 23376) (by decide) (by decide) p23376 c23632 (by decide)
  have p23888 : computed 18768 23888 = 1807043006987634 :=
    computed_join (b := 23632) (by decide) (by decide) p23632 c23888 (by decide)
  have p24144 : computed 18768 24144 = 1896001042757319 :=
    computed_join (b := 23888) (by decide) (by decide) p23888 c24144 (by decide)
  have p24400 : computed 18768 24400 = 1952240329317266 :=
    computed_join (b := 24144) (by decide) (by decide) p24144 c24400 (by decide)
  have p24656 : computed 18768 24656 = 2010306693699237 :=
    computed_join (b := 24400) (by decide) (by decide) p24400 c24656 (by decide)
  have p24912 : computed 18768 24912 = 2072550941386090 :=
    computed_join (b := 24656) (by decide) (by decide) p24656 c24912 (by decide)
  have p25168 : computed 18768 25168 = 2138841807329051 :=
    computed_join (b := 24912) (by decide) (by decide) p24912 c25168 (by decide)
  have p25424 : computed 18768 25424 = 2206308546822296 :=
    computed_join (b := 25168) (by decide) (by decide) p25168 c25424 (by decide)
  have p25680 : computed 18768 25680 = 2272242369777767 :=
    computed_join (b := 25424) (by decide) (by decide) p25424 c25680 (by decide)
  have p25936 : computed 18768 25936 = 2331865920140320 :=
    computed_join (b := 25680) (by decide) (by decide) p25680 c25936 (by decide)
  have p26192 : computed 18768 26192 = 2394933843421267 :=
    computed_join (b := 25936) (by decide) (by decide) p25936 c26192 (by decide)
  have p26448 : computed 18768 26448 = 2456447870192777 :=
    computed_join (b := 26192) (by decide) (by decide) p26192 c26448 (by decide)
  have p26704 : computed 18768 26704 = 2512002164442031 :=
    computed_join (b := 26448) (by decide) (by decide) p26448 c26704 (by decide)
  have p26960 : computed 18768 26960 = 2577545267727162 :=
    computed_join (b := 26704) (by decide) (by decide) p26704 c26960 (by decide)
  have p27216 : computed 18768 27216 = 2625986709209957 :=
    computed_join (b := 26960) (by decide) (by decide) p26960 c27216 (by decide)
  have p27472 : computed 18768 27472 = 2671050549176965 :=
    computed_join (b := 27216) (by decide) (by decide) p27216 c27472 (by decide)
  have p27728 : computed 18768 27728 = 2715001305438562 :=
    computed_join (b := 27472) (by decide) (by decide) p27472 c27728 (by decide)
  exact p27728

run_cmd do IO.println s!"semiprime part end {← IO.monoMsNow}"

#print axioms checked

end FourthSemiprimePart3
