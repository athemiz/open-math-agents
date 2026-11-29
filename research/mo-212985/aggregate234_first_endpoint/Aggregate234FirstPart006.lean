import SomaDaMascaraPrima
import TabelaParaSomasAgregadas

namespace OMA.S_mo_212985.BitSieve.Certified.Aggregate234FirstPart006

open Progress AggregateRows
open Lean Elab Tactic

set_option maxRecDepth 160000
set_option maxHeartbeats 0

local elab "kernel_rfl" : tactic => do
  let goal ← getMainGoal
  match ← goal.getType with
  | .app (.app (.app (.const ``Eq us) α) _) rhs =>
    goal.assign (mkApp2 (mkConst ``Eq.refl us) α rhs)
    replaceMainGoal []
  | _ => throwError "expected an equality"

private theorem delta_133693440 : primes (133693440 : ℤ) = primes (133431296 : ℤ) + 1860788090114 :=
  aggregate_segment (a := 133431296) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (133431296+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (133431296+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_133955584 : primes (133955584 : ℤ) = primes (133693440 : ℤ) + 1867787010975 :=
  aggregate_segment (a := 133693440) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (133693440+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (133693440+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_134217728 : primes (134217728 : ℤ) = primes (133955584 : ℤ) + 1878686414471 :=
  aggregate_segment (a := 133955584) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (133955584+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (133955584+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_134479872 : primes (134479872 : ℤ) = primes (134217728 : ℤ) + 1894585298598 :=
  aggregate_segment (a := 134217728) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (134217728+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (134217728+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_134742016 : primes (134742016 : ℤ) = primes (134479872 : ℤ) + 1880792778674 :=
  aggregate_segment (a := 134479872) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (134479872+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (134479872+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_135004160 : primes (135004160 : ℤ) = primes (134742016 : ℤ) + 1897124452740 :=
  aggregate_segment (a := 134742016) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (134742016+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (134742016+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_135266304 : primes (135266304 : ℤ) = primes (135004160 : ℤ) + 1893372856169 :=
  aggregate_segment (a := 135004160) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (135004160+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (135004160+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_135528448 : primes (135528448 : ℤ) = primes (135266304 : ℤ) + 1891635819497 :=
  aggregate_segment (a := 135266304) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (135266304+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (135266304+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_135790592 : primes (135790592 : ℤ) = primes (135528448 : ℤ) + 1885533216179 :=
  aggregate_segment (a := 135528448) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (135528448+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (135528448+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_136052736 : primes (136052736 : ℤ) = primes (135790592 : ℤ) + 1897736747256 :=
  aggregate_segment (a := 135790592) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (135790592+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (135790592+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_136314880 : primes (136314880 : ℤ) = primes (136052736 : ℤ) + 1899624770505 :=
  aggregate_segment (a := 136052736) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (136052736+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (136052736+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_136577024 : primes (136577024 : ℤ) = primes (136314880 : ℤ) + 1931254813310 :=
  aggregate_segment (a := 136314880) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (136314880+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (136314880+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_136839168 : primes (136839168 : ℤ) = primes (136577024 : ℤ) + 1914453618484 :=
  aggregate_segment (a := 136577024) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (136577024+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (136577024+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_137101312 : primes (137101312 : ℤ) = primes (136839168 : ℤ) + 1913475235010 :=
  aggregate_segment (a := 136839168) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (136839168+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (136839168+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_137363456 : primes (137363456 : ℤ) = primes (137101312 : ℤ) + 1914946756486 :=
  aggregate_segment (a := 137101312) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (137101312+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (137101312+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_137625600 : primes (137625600 : ℤ) = primes (137363456 : ℤ) + 1942524265988 :=
  aggregate_segment (a := 137363456) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (137363456+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (137363456+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_137887744 : primes (137887744 : ℤ) = primes (137625600 : ℤ) + 1907520072051 :=
  aggregate_segment (a := 137625600) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (137625600+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (137625600+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_138149888 : primes (138149888 : ℤ) = primes (137887744 : ℤ) + 1922465812617 :=
  aggregate_segment (a := 137887744) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (137887744+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (137887744+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_138412032 : primes (138412032 : ℤ) = primes (138149888 : ℤ) + 1928335153471 :=
  aggregate_segment (a := 138149888) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (138149888+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (138149888+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_138674176 : primes (138674176 : ℤ) = primes (138412032 : ℤ) + 1931426571515 :=
  aggregate_segment (a := 138412032) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (138412032+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (138412032+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_138936320 : primes (138936320 : ℤ) = primes (138674176 : ℤ) + 1947297623719 :=
  aggregate_segment (a := 138674176) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (138674176+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (138674176+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_139198464 : primes (139198464 : ℤ) = primes (138936320 : ℤ) + 1939565401657 :=
  aggregate_segment (a := 138936320) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (138936320+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (138936320+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_139460608 : primes (139460608 : ℤ) = primes (139198464 : ℤ) + 1956189773454 :=
  aggregate_segment (a := 139198464) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (139198464+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (139198464+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_139722752 : primes (139722752 : ℤ) = primes (139460608 : ℤ) + 1953588118607 :=
  aggregate_segment (a := 139460608) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (139460608+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (139460608+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_139984896 : primes (139984896 : ℤ) = primes (139722752 : ℤ) + 1962852598395 :=
  aggregate_segment (a := 139722752) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (139722752+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (139722752+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_140247040 : primes (140247040 : ℤ) = primes (139984896 : ℤ) + 1950688556622 :=
  aggregate_segment (a := 139984896) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (139984896+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (139984896+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_140509184 : primes (140509184 : ℤ) = primes (140247040 : ℤ) + 1956586500076 :=
  aggregate_segment (a := 140247040) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (140247040+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (140247040+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_140771328 : primes (140771328 : ℤ) = primes (140509184 : ℤ) + 1964603737027 :=
  aggregate_segment (a := 140509184) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (140509184+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (140509184+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_141033472 : primes (141033472 : ℤ) = primes (140771328 : ℤ) + 1951786717696 :=
  aggregate_segment (a := 140771328) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (140771328+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (140771328+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_141295616 : primes (141295616 : ℤ) = primes (141033472 : ℤ) + 1969957342197 :=
  aggregate_segment (a := 141033472) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (141033472+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (141033472+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_141557760 : primes (141557760 : ℤ) = primes (141295616 : ℤ) + 1977845376483 :=
  aggregate_segment (a := 141295616) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (141295616+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (141295616+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_141819904 : primes (141819904 : ℤ) = primes (141557760 : ℤ) + 1977546772077 :=
  aggregate_segment (a := 141557760) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (141557760+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (141557760+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_142082048 : primes (142082048 : ℤ) = primes (141819904 : ℤ) + 1997112195597 :=
  aggregate_segment (a := 141819904) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (141819904+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (141819904+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_142344192 : primes (142344192 : ℤ) = primes (142082048 : ℤ) + 1990840755915 :=
  aggregate_segment (a := 142082048) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (142082048+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (142082048+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_142606336 : primes (142606336 : ℤ) = primes (142344192 : ℤ) + 1992364491802 :=
  aggregate_segment (a := 142344192) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (142344192+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (142344192+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_142868480 : primes (142868480 : ℤ) = primes (142606336 : ℤ) + 1998899525296 :=
  aggregate_segment (a := 142606336) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (142606336+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (142606336+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_143130624 : primes (143130624 : ℤ) = primes (142868480 : ℤ) + 2002850464044 :=
  aggregate_segment (a := 142868480) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (142868480+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (142868480+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_143392768 : primes (143392768 : ℤ) = primes (143130624 : ℤ) + 2004521368252 :=
  aggregate_segment (a := 143130624) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (143130624+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (143130624+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_143654912 : primes (143654912 : ℤ) = primes (143392768 : ℤ) + 2006168995412 :=
  aggregate_segment (a := 143392768) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (143392768+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (143392768+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_143917056 : primes (143917056 : ℤ) = primes (143654912 : ℤ) + 2008975541338 :=
  aggregate_segment (a := 143654912) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (143654912+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (143654912+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_144179200 : primes (144179200 : ℤ) = primes (143917056 : ℤ) + 2013935037735 :=
  aggregate_segment (a := 143917056) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (143917056+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (143917056+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_144441344 : primes (144441344 : ℤ) = primes (144179200 : ℤ) + 2028427773566 :=
  aggregate_segment (a := 144179200) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (144179200+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (144179200+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_144703488 : primes (144703488 : ℤ) = primes (144441344 : ℤ) + 2011298638296 :=
  aggregate_segment (a := 144441344) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (144441344+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (144441344+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_144965632 : primes (144965632 : ℤ) = primes (144703488 : ℤ) + 2007558385247 :=
  aggregate_segment (a := 144703488) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (144703488+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (144703488+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_145227776 : primes (145227776 : ℤ) = primes (144965632 : ℤ) + 2006826744205 :=
  aggregate_segment (a := 144965632) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (144965632+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (144965632+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_145489920 : primes (145489920 : ℤ) = primes (145227776 : ℤ) + 2029784152710 :=
  aggregate_segment (a := 145227776) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (145227776+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (145227776+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_145752064 : primes (145752064 : ℤ) = primes (145489920 : ℤ) + 2040009403987 :=
  aggregate_segment (a := 145489920) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (145489920+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (145489920+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_146014208 : primes (146014208 : ℤ) = primes (145752064 : ℤ) + 2038145601929 :=
  aggregate_segment (a := 145752064) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (145752064+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (145752064+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_146276352 : primes (146276352 : ℤ) = primes (146014208 : ℤ) + 2044867407632 :=
  aggregate_segment (a := 146014208) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (146014208+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (146014208+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_146538496 : primes (146538496 : ℤ) = primes (146276352 : ℤ) + 2031550322506 :=
  aggregate_segment (a := 146276352) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (146276352+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (146276352+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_146800640 : primes (146800640 : ℤ) = primes (146538496 : ℤ) + 2051908318870 :=
  aggregate_segment (a := 146538496) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (146538496+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (146538496+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

theorem endpoint (anchor : primes (133431296 : ℤ) = 489241408330402) : primes (146800640 : ℤ) = 589110031726861 := by
  have prefix_133693440 : primes (133693440 : ℤ) = 491102196420516 := by
    calc
      primes (133693440 : ℤ) = primes (133431296 : ℤ) + 1860788090114 := delta_133693440
      _ = (489241408330402 : ℤ) + 1860788090114 := congrArg (· + (1860788090114 : ℤ)) anchor
      _ = 491102196420516 := rfl
  have prefix_133955584 : primes (133955584 : ℤ) = 492969983431491 := by
    calc
      primes (133955584 : ℤ) = primes (133693440 : ℤ) + 1867787010975 := delta_133955584
      _ = (491102196420516 : ℤ) + 1867787010975 := congrArg (· + (1867787010975 : ℤ)) prefix_133693440
      _ = 492969983431491 := rfl
  have prefix_134217728 : primes (134217728 : ℤ) = 494848669845962 := by
    calc
      primes (134217728 : ℤ) = primes (133955584 : ℤ) + 1878686414471 := delta_134217728
      _ = (492969983431491 : ℤ) + 1878686414471 := congrArg (· + (1878686414471 : ℤ)) prefix_133955584
      _ = 494848669845962 := rfl
  have prefix_134479872 : primes (134479872 : ℤ) = 496743255144560 := by
    calc
      primes (134479872 : ℤ) = primes (134217728 : ℤ) + 1894585298598 := delta_134479872
      _ = (494848669845962 : ℤ) + 1894585298598 := congrArg (· + (1894585298598 : ℤ)) prefix_134217728
      _ = 496743255144560 := rfl
  have prefix_134742016 : primes (134742016 : ℤ) = 498624047923234 := by
    calc
      primes (134742016 : ℤ) = primes (134479872 : ℤ) + 1880792778674 := delta_134742016
      _ = (496743255144560 : ℤ) + 1880792778674 := congrArg (· + (1880792778674 : ℤ)) prefix_134479872
      _ = 498624047923234 := rfl
  have prefix_135004160 : primes (135004160 : ℤ) = 500521172375974 := by
    calc
      primes (135004160 : ℤ) = primes (134742016 : ℤ) + 1897124452740 := delta_135004160
      _ = (498624047923234 : ℤ) + 1897124452740 := congrArg (· + (1897124452740 : ℤ)) prefix_134742016
      _ = 500521172375974 := rfl
  have prefix_135266304 : primes (135266304 : ℤ) = 502414545232143 := by
    calc
      primes (135266304 : ℤ) = primes (135004160 : ℤ) + 1893372856169 := delta_135266304
      _ = (500521172375974 : ℤ) + 1893372856169 := congrArg (· + (1893372856169 : ℤ)) prefix_135004160
      _ = 502414545232143 := rfl
  have prefix_135528448 : primes (135528448 : ℤ) = 504306181051640 := by
    calc
      primes (135528448 : ℤ) = primes (135266304 : ℤ) + 1891635819497 := delta_135528448
      _ = (502414545232143 : ℤ) + 1891635819497 := congrArg (· + (1891635819497 : ℤ)) prefix_135266304
      _ = 504306181051640 := rfl
  have prefix_135790592 : primes (135790592 : ℤ) = 506191714267819 := by
    calc
      primes (135790592 : ℤ) = primes (135528448 : ℤ) + 1885533216179 := delta_135790592
      _ = (504306181051640 : ℤ) + 1885533216179 := congrArg (· + (1885533216179 : ℤ)) prefix_135528448
      _ = 506191714267819 := rfl
  have prefix_136052736 : primes (136052736 : ℤ) = 508089451015075 := by
    calc
      primes (136052736 : ℤ) = primes (135790592 : ℤ) + 1897736747256 := delta_136052736
      _ = (506191714267819 : ℤ) + 1897736747256 := congrArg (· + (1897736747256 : ℤ)) prefix_135790592
      _ = 508089451015075 := rfl
  have prefix_136314880 : primes (136314880 : ℤ) = 509989075785580 := by
    calc
      primes (136314880 : ℤ) = primes (136052736 : ℤ) + 1899624770505 := delta_136314880
      _ = (508089451015075 : ℤ) + 1899624770505 := congrArg (· + (1899624770505 : ℤ)) prefix_136052736
      _ = 509989075785580 := rfl
  have prefix_136577024 : primes (136577024 : ℤ) = 511920330598890 := by
    calc
      primes (136577024 : ℤ) = primes (136314880 : ℤ) + 1931254813310 := delta_136577024
      _ = (509989075785580 : ℤ) + 1931254813310 := congrArg (· + (1931254813310 : ℤ)) prefix_136314880
      _ = 511920330598890 := rfl
  have prefix_136839168 : primes (136839168 : ℤ) = 513834784217374 := by
    calc
      primes (136839168 : ℤ) = primes (136577024 : ℤ) + 1914453618484 := delta_136839168
      _ = (511920330598890 : ℤ) + 1914453618484 := congrArg (· + (1914453618484 : ℤ)) prefix_136577024
      _ = 513834784217374 := rfl
  have prefix_137101312 : primes (137101312 : ℤ) = 515748259452384 := by
    calc
      primes (137101312 : ℤ) = primes (136839168 : ℤ) + 1913475235010 := delta_137101312
      _ = (513834784217374 : ℤ) + 1913475235010 := congrArg (· + (1913475235010 : ℤ)) prefix_136839168
      _ = 515748259452384 := rfl
  have prefix_137363456 : primes (137363456 : ℤ) = 517663206208870 := by
    calc
      primes (137363456 : ℤ) = primes (137101312 : ℤ) + 1914946756486 := delta_137363456
      _ = (515748259452384 : ℤ) + 1914946756486 := congrArg (· + (1914946756486 : ℤ)) prefix_137101312
      _ = 517663206208870 := rfl
  have prefix_137625600 : primes (137625600 : ℤ) = 519605730474858 := by
    calc
      primes (137625600 : ℤ) = primes (137363456 : ℤ) + 1942524265988 := delta_137625600
      _ = (517663206208870 : ℤ) + 1942524265988 := congrArg (· + (1942524265988 : ℤ)) prefix_137363456
      _ = 519605730474858 := rfl
  have prefix_137887744 : primes (137887744 : ℤ) = 521513250546909 := by
    calc
      primes (137887744 : ℤ) = primes (137625600 : ℤ) + 1907520072051 := delta_137887744
      _ = (519605730474858 : ℤ) + 1907520072051 := congrArg (· + (1907520072051 : ℤ)) prefix_137625600
      _ = 521513250546909 := rfl
  have prefix_138149888 : primes (138149888 : ℤ) = 523435716359526 := by
    calc
      primes (138149888 : ℤ) = primes (137887744 : ℤ) + 1922465812617 := delta_138149888
      _ = (521513250546909 : ℤ) + 1922465812617 := congrArg (· + (1922465812617 : ℤ)) prefix_137887744
      _ = 523435716359526 := rfl
  have prefix_138412032 : primes (138412032 : ℤ) = 525364051512997 := by
    calc
      primes (138412032 : ℤ) = primes (138149888 : ℤ) + 1928335153471 := delta_138412032
      _ = (523435716359526 : ℤ) + 1928335153471 := congrArg (· + (1928335153471 : ℤ)) prefix_138149888
      _ = 525364051512997 := rfl
  have prefix_138674176 : primes (138674176 : ℤ) = 527295478084512 := by
    calc
      primes (138674176 : ℤ) = primes (138412032 : ℤ) + 1931426571515 := delta_138674176
      _ = (525364051512997 : ℤ) + 1931426571515 := congrArg (· + (1931426571515 : ℤ)) prefix_138412032
      _ = 527295478084512 := rfl
  have prefix_138936320 : primes (138936320 : ℤ) = 529242775708231 := by
    calc
      primes (138936320 : ℤ) = primes (138674176 : ℤ) + 1947297623719 := delta_138936320
      _ = (527295478084512 : ℤ) + 1947297623719 := congrArg (· + (1947297623719 : ℤ)) prefix_138674176
      _ = 529242775708231 := rfl
  have prefix_139198464 : primes (139198464 : ℤ) = 531182341109888 := by
    calc
      primes (139198464 : ℤ) = primes (138936320 : ℤ) + 1939565401657 := delta_139198464
      _ = (529242775708231 : ℤ) + 1939565401657 := congrArg (· + (1939565401657 : ℤ)) prefix_138936320
      _ = 531182341109888 := rfl
  have prefix_139460608 : primes (139460608 : ℤ) = 533138530883342 := by
    calc
      primes (139460608 : ℤ) = primes (139198464 : ℤ) + 1956189773454 := delta_139460608
      _ = (531182341109888 : ℤ) + 1956189773454 := congrArg (· + (1956189773454 : ℤ)) prefix_139198464
      _ = 533138530883342 := rfl
  have prefix_139722752 : primes (139722752 : ℤ) = 535092119001949 := by
    calc
      primes (139722752 : ℤ) = primes (139460608 : ℤ) + 1953588118607 := delta_139722752
      _ = (533138530883342 : ℤ) + 1953588118607 := congrArg (· + (1953588118607 : ℤ)) prefix_139460608
      _ = 535092119001949 := rfl
  have prefix_139984896 : primes (139984896 : ℤ) = 537054971600344 := by
    calc
      primes (139984896 : ℤ) = primes (139722752 : ℤ) + 1962852598395 := delta_139984896
      _ = (535092119001949 : ℤ) + 1962852598395 := congrArg (· + (1962852598395 : ℤ)) prefix_139722752
      _ = 537054971600344 := rfl
  have prefix_140247040 : primes (140247040 : ℤ) = 539005660156966 := by
    calc
      primes (140247040 : ℤ) = primes (139984896 : ℤ) + 1950688556622 := delta_140247040
      _ = (537054971600344 : ℤ) + 1950688556622 := congrArg (· + (1950688556622 : ℤ)) prefix_139984896
      _ = 539005660156966 := rfl
  have prefix_140509184 : primes (140509184 : ℤ) = 540962246657042 := by
    calc
      primes (140509184 : ℤ) = primes (140247040 : ℤ) + 1956586500076 := delta_140509184
      _ = (539005660156966 : ℤ) + 1956586500076 := congrArg (· + (1956586500076 : ℤ)) prefix_140247040
      _ = 540962246657042 := rfl
  have prefix_140771328 : primes (140771328 : ℤ) = 542926850394069 := by
    calc
      primes (140771328 : ℤ) = primes (140509184 : ℤ) + 1964603737027 := delta_140771328
      _ = (540962246657042 : ℤ) + 1964603737027 := congrArg (· + (1964603737027 : ℤ)) prefix_140509184
      _ = 542926850394069 := rfl
  have prefix_141033472 : primes (141033472 : ℤ) = 544878637111765 := by
    calc
      primes (141033472 : ℤ) = primes (140771328 : ℤ) + 1951786717696 := delta_141033472
      _ = (542926850394069 : ℤ) + 1951786717696 := congrArg (· + (1951786717696 : ℤ)) prefix_140771328
      _ = 544878637111765 := rfl
  have prefix_141295616 : primes (141295616 : ℤ) = 546848594453962 := by
    calc
      primes (141295616 : ℤ) = primes (141033472 : ℤ) + 1969957342197 := delta_141295616
      _ = (544878637111765 : ℤ) + 1969957342197 := congrArg (· + (1969957342197 : ℤ)) prefix_141033472
      _ = 546848594453962 := rfl
  have prefix_141557760 : primes (141557760 : ℤ) = 548826439830445 := by
    calc
      primes (141557760 : ℤ) = primes (141295616 : ℤ) + 1977845376483 := delta_141557760
      _ = (546848594453962 : ℤ) + 1977845376483 := congrArg (· + (1977845376483 : ℤ)) prefix_141295616
      _ = 548826439830445 := rfl
  have prefix_141819904 : primes (141819904 : ℤ) = 550803986602522 := by
    calc
      primes (141819904 : ℤ) = primes (141557760 : ℤ) + 1977546772077 := delta_141819904
      _ = (548826439830445 : ℤ) + 1977546772077 := congrArg (· + (1977546772077 : ℤ)) prefix_141557760
      _ = 550803986602522 := rfl
  have prefix_142082048 : primes (142082048 : ℤ) = 552801098798119 := by
    calc
      primes (142082048 : ℤ) = primes (141819904 : ℤ) + 1997112195597 := delta_142082048
      _ = (550803986602522 : ℤ) + 1997112195597 := congrArg (· + (1997112195597 : ℤ)) prefix_141819904
      _ = 552801098798119 := rfl
  have prefix_142344192 : primes (142344192 : ℤ) = 554791939554034 := by
    calc
      primes (142344192 : ℤ) = primes (142082048 : ℤ) + 1990840755915 := delta_142344192
      _ = (552801098798119 : ℤ) + 1990840755915 := congrArg (· + (1990840755915 : ℤ)) prefix_142082048
      _ = 554791939554034 := rfl
  have prefix_142606336 : primes (142606336 : ℤ) = 556784304045836 := by
    calc
      primes (142606336 : ℤ) = primes (142344192 : ℤ) + 1992364491802 := delta_142606336
      _ = (554791939554034 : ℤ) + 1992364491802 := congrArg (· + (1992364491802 : ℤ)) prefix_142344192
      _ = 556784304045836 := rfl
  have prefix_142868480 : primes (142868480 : ℤ) = 558783203571132 := by
    calc
      primes (142868480 : ℤ) = primes (142606336 : ℤ) + 1998899525296 := delta_142868480
      _ = (556784304045836 : ℤ) + 1998899525296 := congrArg (· + (1998899525296 : ℤ)) prefix_142606336
      _ = 558783203571132 := rfl
  have prefix_143130624 : primes (143130624 : ℤ) = 560786054035176 := by
    calc
      primes (143130624 : ℤ) = primes (142868480 : ℤ) + 2002850464044 := delta_143130624
      _ = (558783203571132 : ℤ) + 2002850464044 := congrArg (· + (2002850464044 : ℤ)) prefix_142868480
      _ = 560786054035176 := rfl
  have prefix_143392768 : primes (143392768 : ℤ) = 562790575403428 := by
    calc
      primes (143392768 : ℤ) = primes (143130624 : ℤ) + 2004521368252 := delta_143392768
      _ = (560786054035176 : ℤ) + 2004521368252 := congrArg (· + (2004521368252 : ℤ)) prefix_143130624
      _ = 562790575403428 := rfl
  have prefix_143654912 : primes (143654912 : ℤ) = 564796744398840 := by
    calc
      primes (143654912 : ℤ) = primes (143392768 : ℤ) + 2006168995412 := delta_143654912
      _ = (562790575403428 : ℤ) + 2006168995412 := congrArg (· + (2006168995412 : ℤ)) prefix_143392768
      _ = 564796744398840 := rfl
  have prefix_143917056 : primes (143917056 : ℤ) = 566805719940178 := by
    calc
      primes (143917056 : ℤ) = primes (143654912 : ℤ) + 2008975541338 := delta_143917056
      _ = (564796744398840 : ℤ) + 2008975541338 := congrArg (· + (2008975541338 : ℤ)) prefix_143654912
      _ = 566805719940178 := rfl
  have prefix_144179200 : primes (144179200 : ℤ) = 568819654977913 := by
    calc
      primes (144179200 : ℤ) = primes (143917056 : ℤ) + 2013935037735 := delta_144179200
      _ = (566805719940178 : ℤ) + 2013935037735 := congrArg (· + (2013935037735 : ℤ)) prefix_143917056
      _ = 568819654977913 := rfl
  have prefix_144441344 : primes (144441344 : ℤ) = 570848082751479 := by
    calc
      primes (144441344 : ℤ) = primes (144179200 : ℤ) + 2028427773566 := delta_144441344
      _ = (568819654977913 : ℤ) + 2028427773566 := congrArg (· + (2028427773566 : ℤ)) prefix_144179200
      _ = 570848082751479 := rfl
  have prefix_144703488 : primes (144703488 : ℤ) = 572859381389775 := by
    calc
      primes (144703488 : ℤ) = primes (144441344 : ℤ) + 2011298638296 := delta_144703488
      _ = (570848082751479 : ℤ) + 2011298638296 := congrArg (· + (2011298638296 : ℤ)) prefix_144441344
      _ = 572859381389775 := rfl
  have prefix_144965632 : primes (144965632 : ℤ) = 574866939775022 := by
    calc
      primes (144965632 : ℤ) = primes (144703488 : ℤ) + 2007558385247 := delta_144965632
      _ = (572859381389775 : ℤ) + 2007558385247 := congrArg (· + (2007558385247 : ℤ)) prefix_144703488
      _ = 574866939775022 := rfl
  have prefix_145227776 : primes (145227776 : ℤ) = 576873766519227 := by
    calc
      primes (145227776 : ℤ) = primes (144965632 : ℤ) + 2006826744205 := delta_145227776
      _ = (574866939775022 : ℤ) + 2006826744205 := congrArg (· + (2006826744205 : ℤ)) prefix_144965632
      _ = 576873766519227 := rfl
  have prefix_145489920 : primes (145489920 : ℤ) = 578903550671937 := by
    calc
      primes (145489920 : ℤ) = primes (145227776 : ℤ) + 2029784152710 := delta_145489920
      _ = (576873766519227 : ℤ) + 2029784152710 := congrArg (· + (2029784152710 : ℤ)) prefix_145227776
      _ = 578903550671937 := rfl
  have prefix_145752064 : primes (145752064 : ℤ) = 580943560075924 := by
    calc
      primes (145752064 : ℤ) = primes (145489920 : ℤ) + 2040009403987 := delta_145752064
      _ = (578903550671937 : ℤ) + 2040009403987 := congrArg (· + (2040009403987 : ℤ)) prefix_145489920
      _ = 580943560075924 := rfl
  have prefix_146014208 : primes (146014208 : ℤ) = 582981705677853 := by
    calc
      primes (146014208 : ℤ) = primes (145752064 : ℤ) + 2038145601929 := delta_146014208
      _ = (580943560075924 : ℤ) + 2038145601929 := congrArg (· + (2038145601929 : ℤ)) prefix_145752064
      _ = 582981705677853 := rfl
  have prefix_146276352 : primes (146276352 : ℤ) = 585026573085485 := by
    calc
      primes (146276352 : ℤ) = primes (146014208 : ℤ) + 2044867407632 := delta_146276352
      _ = (582981705677853 : ℤ) + 2044867407632 := congrArg (· + (2044867407632 : ℤ)) prefix_146014208
      _ = 585026573085485 := rfl
  have prefix_146538496 : primes (146538496 : ℤ) = 587058123407991 := by
    calc
      primes (146538496 : ℤ) = primes (146276352 : ℤ) + 2031550322506 := delta_146538496
      _ = (585026573085485 : ℤ) + 2031550322506 := congrArg (· + (2031550322506 : ℤ)) prefix_146276352
      _ = 587058123407991 := rfl
  have prefix_146800640 : primes (146800640 : ℤ) = 589110031726861 := by
    calc
      primes (146800640 : ℤ) = primes (146538496 : ℤ) + 2051908318870 := delta_146800640
      _ = (587058123407991 : ℤ) + 2051908318870 := congrArg (· + (2051908318870 : ℤ)) prefix_146538496
      _ = 589110031726861 := rfl
  exact prefix_146800640

#print axioms endpoint

end OMA.S_mo_212985.BitSieve.Certified.Aggregate234FirstPart006
