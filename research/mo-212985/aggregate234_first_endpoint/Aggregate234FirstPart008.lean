import SomaDaMascaraPrima
import TabelaParaSomasAgregadas

namespace OMA.S_mo_212985.BitSieve.Certified.Aggregate234FirstPart008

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

private theorem delta_160432128 : primes (160432128 : ℤ) = primes (160169984 : ℤ) + 2213917755601 :=
  aggregate_segment (a := 160169984) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (160169984+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (160169984+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_160694272 : primes (160694272 : ℤ) = primes (160432128 : ℤ) + 2240172417912 :=
  aggregate_segment (a := 160432128) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (160432128+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (160432128+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_160956416 : primes (160956416 : ℤ) = primes (160694272 : ℤ) + 2244965625977 :=
  aggregate_segment (a := 160694272) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (160694272+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (160694272+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_161218560 : primes (161218560 : ℤ) = primes (160956416 : ℤ) + 2231707374616 :=
  aggregate_segment (a := 160956416) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (160956416+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (160956416+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_161480704 : primes (161480704 : ℤ) = primes (161218560 : ℤ) + 2212747692838 :=
  aggregate_segment (a := 161218560) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (161218560+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (161218560+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_161742848 : primes (161742848 : ℤ) = primes (161480704 : ℤ) + 2240740433255 :=
  aggregate_segment (a := 161480704) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (161480704+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (161480704+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_162004992 : primes (162004992 : ℤ) = primes (161742848 : ℤ) + 2238553318147 :=
  aggregate_segment (a := 161742848) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (161742848+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (161742848+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_162267136 : primes (162267136 : ℤ) = primes (162004992 : ℤ) + 2246556023508 :=
  aggregate_segment (a := 162004992) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (162004992+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (162004992+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_162529280 : primes (162529280 : ℤ) = primes (162267136 : ℤ) + 2252619405183 :=
  aggregate_segment (a := 162267136) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (162267136+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (162267136+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_162791424 : primes (162791424 : ℤ) = primes (162529280 : ℤ) + 2253494517654 :=
  aggregate_segment (a := 162529280) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (162529280+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (162529280+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_163053568 : primes (163053568 : ℤ) = primes (162791424 : ℤ) + 2264293303398 :=
  aggregate_segment (a := 162791424) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (162791424+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (162791424+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_163315712 : primes (163315712 : ℤ) = primes (163053568 : ℤ) + 2267620133856 :=
  aggregate_segment (a := 163053568) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (163053568+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (163053568+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_163577856 : primes (163577856 : ℤ) = primes (163315712 : ℤ) + 2282046489534 :=
  aggregate_segment (a := 163315712) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (163315712+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (163315712+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_163840000 : primes (163840000 : ℤ) = primes (163577856 : ℤ) + 2268515870563 :=
  aggregate_segment (a := 163577856) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (163577856+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (163577856+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_164102144 : primes (164102144 : ℤ) = primes (163840000 : ℤ) + 2272953130508 :=
  aggregate_segment (a := 163840000) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (163840000+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (163840000+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_164364288 : primes (164364288 : ℤ) = primes (164102144 : ℤ) + 2269868559263 :=
  aggregate_segment (a := 164102144) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (164102144+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (164102144+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_164626432 : primes (164626432 : ℤ) = primes (164364288 : ℤ) + 2286488728284 :=
  aggregate_segment (a := 164364288) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (164364288+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (164364288+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_164888576 : primes (164888576 : ℤ) = primes (164626432 : ℤ) + 2272992731260 :=
  aggregate_segment (a := 164626432) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (164626432+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (164626432+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_165150720 : primes (165150720 : ℤ) = primes (164888576 : ℤ) + 2284037634001 :=
  aggregate_segment (a := 164888576) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (164888576+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (164888576+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_165412864 : primes (165412864 : ℤ) = primes (165150720 : ℤ) + 2273446515933 :=
  aggregate_segment (a := 165150720) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (165150720+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (165150720+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_165675008 : primes (165675008 : ℤ) = primes (165412864 : ℤ) + 2283335358845 :=
  aggregate_segment (a := 165412864) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (165412864+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (165412864+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_165937152 : primes (165937152 : ℤ) = primes (165675008 : ℤ) + 2297241555451 :=
  aggregate_segment (a := 165675008) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (165675008+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (165675008+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_166199296 : primes (166199296 : ℤ) = primes (165937152 : ℤ) + 2297716641392 :=
  aggregate_segment (a := 165937152) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (165937152+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (165937152+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_166461440 : primes (166461440 : ℤ) = primes (166199296 : ℤ) + 2318141361299 :=
  aggregate_segment (a := 166199296) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (166199296+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (166199296+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_166723584 : primes (166723584 : ℤ) = primes (166461440 : ℤ) + 2313129653911 :=
  aggregate_segment (a := 166461440) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (166461440+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (166461440+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_166985728 : primes (166985728 : ℤ) = primes (166723584 : ℤ) + 2302927659084 :=
  aggregate_segment (a := 166723584) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (166723584+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (166723584+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_167247872 : primes (167247872 : ℤ) = primes (166985728 : ℤ) + 2325594107158 :=
  aggregate_segment (a := 166985728) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (166985728+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (166985728+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_167510016 : primes (167510016 : ℤ) = primes (167247872 : ℤ) + 2321551309584 :=
  aggregate_segment (a := 167247872) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (167247872+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (167247872+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_167772160 : primes (167772160 : ℤ) = primes (167510016 : ℤ) + 2320661088155 :=
  aggregate_segment (a := 167510016) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (167510016+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (167510016+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_168034304 : primes (168034304 : ℤ) = primes (167772160 : ℤ) + 2324957226645 :=
  aggregate_segment (a := 167772160) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (167772160+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (167772160+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_168296448 : primes (168296448 : ℤ) = primes (168034304 : ℤ) + 2323712184516 :=
  aggregate_segment (a := 168034304) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (168034304+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (168034304+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_168558592 : primes (168558592 : ℤ) = primes (168296448 : ℤ) + 2324294753660 :=
  aggregate_segment (a := 168296448) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (168296448+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (168296448+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_168820736 : primes (168820736 : ℤ) = primes (168558592 : ℤ) + 2339040582220 :=
  aggregate_segment (a := 168558592) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (168558592+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (168558592+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_169082880 : primes (169082880 : ℤ) = primes (168820736 : ℤ) + 2345894172023 :=
  aggregate_segment (a := 168820736) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (168820736+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (168820736+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_169345024 : primes (169345024 : ℤ) = primes (169082880 : ℤ) + 2341243378664 :=
  aggregate_segment (a := 169082880) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (169082880+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (169082880+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_169607168 : primes (169607168 : ℤ) = primes (169345024 : ℤ) + 2368928681636 :=
  aggregate_segment (a := 169345024) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (169345024+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (169345024+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_169869312 : primes (169869312 : ℤ) = primes (169607168 : ℤ) + 2340865842029 :=
  aggregate_segment (a := 169607168) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (169607168+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (169607168+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_170131456 : primes (170131456 : ℤ) = primes (169869312 : ℤ) + 2354001983481 :=
  aggregate_segment (a := 169869312) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (169869312+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (169869312+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_170393600 : primes (170393600 : ℤ) = primes (170131456 : ℤ) + 2360515023274 :=
  aggregate_segment (a := 170131456) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (170131456+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (170131456+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_170655744 : primes (170655744 : ℤ) = primes (170393600 : ℤ) + 2350853647836 :=
  aggregate_segment (a := 170393600) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (170393600+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (170393600+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_170917888 : primes (170917888 : ℤ) = primes (170655744 : ℤ) + 2352422489734 :=
  aggregate_segment (a := 170655744) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (170655744+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (170655744+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_171180032 : primes (171180032 : ℤ) = primes (170917888 : ℤ) + 2387162108522 :=
  aggregate_segment (a := 170917888) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (170917888+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (170917888+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_171442176 : primes (171442176 : ℤ) = primes (171180032 : ℤ) + 2375229647255 :=
  aggregate_segment (a := 171180032) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (171180032+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (171180032+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_171704320 : primes (171704320 : ℤ) = primes (171442176 : ℤ) + 2360847259130 :=
  aggregate_segment (a := 171442176) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (171442176+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (171442176+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_171966464 : primes (171966464 : ℤ) = primes (171704320 : ℤ) + 2383349523050 :=
  aggregate_segment (a := 171704320) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (171704320+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (171704320+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_172228608 : primes (172228608 : ℤ) = primes (171966464 : ℤ) + 2372533768868 :=
  aggregate_segment (a := 171966464) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (171966464+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (171966464+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_172490752 : primes (172490752 : ℤ) = primes (172228608 : ℤ) + 2387517504888 :=
  aggregate_segment (a := 172228608) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (172228608+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (172228608+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_172752896 : primes (172752896 : ℤ) = primes (172490752 : ℤ) + 2385456952433 :=
  aggregate_segment (a := 172490752) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (172490752+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (172490752+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_173015040 : primes (173015040 : ℤ) = primes (172752896 : ℤ) + 2386320195993 :=
  aggregate_segment (a := 172752896) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (172752896+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (172752896+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_173277184 : primes (173277184 : ℤ) = primes (173015040 : ℤ) + 2388371850420 :=
  aggregate_segment (a := 173015040) (offset := 0) (k := 262144) (depth := 18)
    (macroMask := lowBits (compositeMask (173015040+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (173015040+1) rows) 262144) 262144)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

private theorem delta_173297087 : primes (173297087 : ℤ) = primes (173277184 : ℤ) + 185243904455 :=
  aggregate_segment (a := 173277184) (offset := 0) (k := 19903) (depth := 15)
    (macroMask := lowBits (compositeMask (173277184+1) rows) 262144) (subMask := lowBits (lowBits (compositeMask (173277184+1) rows) 262144) 19903)
    rows_ok (by decide) (by decide) (by decide) (by rfl)
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)

theorem endpoint (anchor : primes (160169984 : ℤ) = 697940928465441) : primes (173297087 : ℤ) = 813577727542343 := by
  have prefix_160432128 : primes (160432128 : ℤ) = 700154846221042 := by
    calc
      primes (160432128 : ℤ) = primes (160169984 : ℤ) + 2213917755601 := delta_160432128
      _ = (697940928465441 : ℤ) + 2213917755601 := congrArg (· + (2213917755601 : ℤ)) anchor
      _ = 700154846221042 := rfl
  have prefix_160694272 : primes (160694272 : ℤ) = 702395018638954 := by
    calc
      primes (160694272 : ℤ) = primes (160432128 : ℤ) + 2240172417912 := delta_160694272
      _ = (700154846221042 : ℤ) + 2240172417912 := congrArg (· + (2240172417912 : ℤ)) prefix_160432128
      _ = 702395018638954 := rfl
  have prefix_160956416 : primes (160956416 : ℤ) = 704639984264931 := by
    calc
      primes (160956416 : ℤ) = primes (160694272 : ℤ) + 2244965625977 := delta_160956416
      _ = (702395018638954 : ℤ) + 2244965625977 := congrArg (· + (2244965625977 : ℤ)) prefix_160694272
      _ = 704639984264931 := rfl
  have prefix_161218560 : primes (161218560 : ℤ) = 706871691639547 := by
    calc
      primes (161218560 : ℤ) = primes (160956416 : ℤ) + 2231707374616 := delta_161218560
      _ = (704639984264931 : ℤ) + 2231707374616 := congrArg (· + (2231707374616 : ℤ)) prefix_160956416
      _ = 706871691639547 := rfl
  have prefix_161480704 : primes (161480704 : ℤ) = 709084439332385 := by
    calc
      primes (161480704 : ℤ) = primes (161218560 : ℤ) + 2212747692838 := delta_161480704
      _ = (706871691639547 : ℤ) + 2212747692838 := congrArg (· + (2212747692838 : ℤ)) prefix_161218560
      _ = 709084439332385 := rfl
  have prefix_161742848 : primes (161742848 : ℤ) = 711325179765640 := by
    calc
      primes (161742848 : ℤ) = primes (161480704 : ℤ) + 2240740433255 := delta_161742848
      _ = (709084439332385 : ℤ) + 2240740433255 := congrArg (· + (2240740433255 : ℤ)) prefix_161480704
      _ = 711325179765640 := rfl
  have prefix_162004992 : primes (162004992 : ℤ) = 713563733083787 := by
    calc
      primes (162004992 : ℤ) = primes (161742848 : ℤ) + 2238553318147 := delta_162004992
      _ = (711325179765640 : ℤ) + 2238553318147 := congrArg (· + (2238553318147 : ℤ)) prefix_161742848
      _ = 713563733083787 := rfl
  have prefix_162267136 : primes (162267136 : ℤ) = 715810289107295 := by
    calc
      primes (162267136 : ℤ) = primes (162004992 : ℤ) + 2246556023508 := delta_162267136
      _ = (713563733083787 : ℤ) + 2246556023508 := congrArg (· + (2246556023508 : ℤ)) prefix_162004992
      _ = 715810289107295 := rfl
  have prefix_162529280 : primes (162529280 : ℤ) = 718062908512478 := by
    calc
      primes (162529280 : ℤ) = primes (162267136 : ℤ) + 2252619405183 := delta_162529280
      _ = (715810289107295 : ℤ) + 2252619405183 := congrArg (· + (2252619405183 : ℤ)) prefix_162267136
      _ = 718062908512478 := rfl
  have prefix_162791424 : primes (162791424 : ℤ) = 720316403030132 := by
    calc
      primes (162791424 : ℤ) = primes (162529280 : ℤ) + 2253494517654 := delta_162791424
      _ = (718062908512478 : ℤ) + 2253494517654 := congrArg (· + (2253494517654 : ℤ)) prefix_162529280
      _ = 720316403030132 := rfl
  have prefix_163053568 : primes (163053568 : ℤ) = 722580696333530 := by
    calc
      primes (163053568 : ℤ) = primes (162791424 : ℤ) + 2264293303398 := delta_163053568
      _ = (720316403030132 : ℤ) + 2264293303398 := congrArg (· + (2264293303398 : ℤ)) prefix_162791424
      _ = 722580696333530 := rfl
  have prefix_163315712 : primes (163315712 : ℤ) = 724848316467386 := by
    calc
      primes (163315712 : ℤ) = primes (163053568 : ℤ) + 2267620133856 := delta_163315712
      _ = (722580696333530 : ℤ) + 2267620133856 := congrArg (· + (2267620133856 : ℤ)) prefix_163053568
      _ = 724848316467386 := rfl
  have prefix_163577856 : primes (163577856 : ℤ) = 727130362956920 := by
    calc
      primes (163577856 : ℤ) = primes (163315712 : ℤ) + 2282046489534 := delta_163577856
      _ = (724848316467386 : ℤ) + 2282046489534 := congrArg (· + (2282046489534 : ℤ)) prefix_163315712
      _ = 727130362956920 := rfl
  have prefix_163840000 : primes (163840000 : ℤ) = 729398878827483 := by
    calc
      primes (163840000 : ℤ) = primes (163577856 : ℤ) + 2268515870563 := delta_163840000
      _ = (727130362956920 : ℤ) + 2268515870563 := congrArg (· + (2268515870563 : ℤ)) prefix_163577856
      _ = 729398878827483 := rfl
  have prefix_164102144 : primes (164102144 : ℤ) = 731671831957991 := by
    calc
      primes (164102144 : ℤ) = primes (163840000 : ℤ) + 2272953130508 := delta_164102144
      _ = (729398878827483 : ℤ) + 2272953130508 := congrArg (· + (2272953130508 : ℤ)) prefix_163840000
      _ = 731671831957991 := rfl
  have prefix_164364288 : primes (164364288 : ℤ) = 733941700517254 := by
    calc
      primes (164364288 : ℤ) = primes (164102144 : ℤ) + 2269868559263 := delta_164364288
      _ = (731671831957991 : ℤ) + 2269868559263 := congrArg (· + (2269868559263 : ℤ)) prefix_164102144
      _ = 733941700517254 := rfl
  have prefix_164626432 : primes (164626432 : ℤ) = 736228189245538 := by
    calc
      primes (164626432 : ℤ) = primes (164364288 : ℤ) + 2286488728284 := delta_164626432
      _ = (733941700517254 : ℤ) + 2286488728284 := congrArg (· + (2286488728284 : ℤ)) prefix_164364288
      _ = 736228189245538 := rfl
  have prefix_164888576 : primes (164888576 : ℤ) = 738501181976798 := by
    calc
      primes (164888576 : ℤ) = primes (164626432 : ℤ) + 2272992731260 := delta_164888576
      _ = (736228189245538 : ℤ) + 2272992731260 := congrArg (· + (2272992731260 : ℤ)) prefix_164626432
      _ = 738501181976798 := rfl
  have prefix_165150720 : primes (165150720 : ℤ) = 740785219610799 := by
    calc
      primes (165150720 : ℤ) = primes (164888576 : ℤ) + 2284037634001 := delta_165150720
      _ = (738501181976798 : ℤ) + 2284037634001 := congrArg (· + (2284037634001 : ℤ)) prefix_164888576
      _ = 740785219610799 := rfl
  have prefix_165412864 : primes (165412864 : ℤ) = 743058666126732 := by
    calc
      primes (165412864 : ℤ) = primes (165150720 : ℤ) + 2273446515933 := delta_165412864
      _ = (740785219610799 : ℤ) + 2273446515933 := congrArg (· + (2273446515933 : ℤ)) prefix_165150720
      _ = 743058666126732 := rfl
  have prefix_165675008 : primes (165675008 : ℤ) = 745342001485577 := by
    calc
      primes (165675008 : ℤ) = primes (165412864 : ℤ) + 2283335358845 := delta_165675008
      _ = (743058666126732 : ℤ) + 2283335358845 := congrArg (· + (2283335358845 : ℤ)) prefix_165412864
      _ = 745342001485577 := rfl
  have prefix_165937152 : primes (165937152 : ℤ) = 747639243041028 := by
    calc
      primes (165937152 : ℤ) = primes (165675008 : ℤ) + 2297241555451 := delta_165937152
      _ = (745342001485577 : ℤ) + 2297241555451 := congrArg (· + (2297241555451 : ℤ)) prefix_165675008
      _ = 747639243041028 := rfl
  have prefix_166199296 : primes (166199296 : ℤ) = 749936959682420 := by
    calc
      primes (166199296 : ℤ) = primes (165937152 : ℤ) + 2297716641392 := delta_166199296
      _ = (747639243041028 : ℤ) + 2297716641392 := congrArg (· + (2297716641392 : ℤ)) prefix_165937152
      _ = 749936959682420 := rfl
  have prefix_166461440 : primes (166461440 : ℤ) = 752255101043719 := by
    calc
      primes (166461440 : ℤ) = primes (166199296 : ℤ) + 2318141361299 := delta_166461440
      _ = (749936959682420 : ℤ) + 2318141361299 := congrArg (· + (2318141361299 : ℤ)) prefix_166199296
      _ = 752255101043719 := rfl
  have prefix_166723584 : primes (166723584 : ℤ) = 754568230697630 := by
    calc
      primes (166723584 : ℤ) = primes (166461440 : ℤ) + 2313129653911 := delta_166723584
      _ = (752255101043719 : ℤ) + 2313129653911 := congrArg (· + (2313129653911 : ℤ)) prefix_166461440
      _ = 754568230697630 := rfl
  have prefix_166985728 : primes (166985728 : ℤ) = 756871158356714 := by
    calc
      primes (166985728 : ℤ) = primes (166723584 : ℤ) + 2302927659084 := delta_166985728
      _ = (754568230697630 : ℤ) + 2302927659084 := congrArg (· + (2302927659084 : ℤ)) prefix_166723584
      _ = 756871158356714 := rfl
  have prefix_167247872 : primes (167247872 : ℤ) = 759196752463872 := by
    calc
      primes (167247872 : ℤ) = primes (166985728 : ℤ) + 2325594107158 := delta_167247872
      _ = (756871158356714 : ℤ) + 2325594107158 := congrArg (· + (2325594107158 : ℤ)) prefix_166985728
      _ = 759196752463872 := rfl
  have prefix_167510016 : primes (167510016 : ℤ) = 761518303773456 := by
    calc
      primes (167510016 : ℤ) = primes (167247872 : ℤ) + 2321551309584 := delta_167510016
      _ = (759196752463872 : ℤ) + 2321551309584 := congrArg (· + (2321551309584 : ℤ)) prefix_167247872
      _ = 761518303773456 := rfl
  have prefix_167772160 : primes (167772160 : ℤ) = 763838964861611 := by
    calc
      primes (167772160 : ℤ) = primes (167510016 : ℤ) + 2320661088155 := delta_167772160
      _ = (761518303773456 : ℤ) + 2320661088155 := congrArg (· + (2320661088155 : ℤ)) prefix_167510016
      _ = 763838964861611 := rfl
  have prefix_168034304 : primes (168034304 : ℤ) = 766163922088256 := by
    calc
      primes (168034304 : ℤ) = primes (167772160 : ℤ) + 2324957226645 := delta_168034304
      _ = (763838964861611 : ℤ) + 2324957226645 := congrArg (· + (2324957226645 : ℤ)) prefix_167772160
      _ = 766163922088256 := rfl
  have prefix_168296448 : primes (168296448 : ℤ) = 768487634272772 := by
    calc
      primes (168296448 : ℤ) = primes (168034304 : ℤ) + 2323712184516 := delta_168296448
      _ = (766163922088256 : ℤ) + 2323712184516 := congrArg (· + (2323712184516 : ℤ)) prefix_168034304
      _ = 768487634272772 := rfl
  have prefix_168558592 : primes (168558592 : ℤ) = 770811929026432 := by
    calc
      primes (168558592 : ℤ) = primes (168296448 : ℤ) + 2324294753660 := delta_168558592
      _ = (768487634272772 : ℤ) + 2324294753660 := congrArg (· + (2324294753660 : ℤ)) prefix_168296448
      _ = 770811929026432 := rfl
  have prefix_168820736 : primes (168820736 : ℤ) = 773150969608652 := by
    calc
      primes (168820736 : ℤ) = primes (168558592 : ℤ) + 2339040582220 := delta_168820736
      _ = (770811929026432 : ℤ) + 2339040582220 := congrArg (· + (2339040582220 : ℤ)) prefix_168558592
      _ = 773150969608652 := rfl
  have prefix_169082880 : primes (169082880 : ℤ) = 775496863780675 := by
    calc
      primes (169082880 : ℤ) = primes (168820736 : ℤ) + 2345894172023 := delta_169082880
      _ = (773150969608652 : ℤ) + 2345894172023 := congrArg (· + (2345894172023 : ℤ)) prefix_168820736
      _ = 775496863780675 := rfl
  have prefix_169345024 : primes (169345024 : ℤ) = 777838107159339 := by
    calc
      primes (169345024 : ℤ) = primes (169082880 : ℤ) + 2341243378664 := delta_169345024
      _ = (775496863780675 : ℤ) + 2341243378664 := congrArg (· + (2341243378664 : ℤ)) prefix_169082880
      _ = 777838107159339 := rfl
  have prefix_169607168 : primes (169607168 : ℤ) = 780207035840975 := by
    calc
      primes (169607168 : ℤ) = primes (169345024 : ℤ) + 2368928681636 := delta_169607168
      _ = (777838107159339 : ℤ) + 2368928681636 := congrArg (· + (2368928681636 : ℤ)) prefix_169345024
      _ = 780207035840975 := rfl
  have prefix_169869312 : primes (169869312 : ℤ) = 782547901683004 := by
    calc
      primes (169869312 : ℤ) = primes (169607168 : ℤ) + 2340865842029 := delta_169869312
      _ = (780207035840975 : ℤ) + 2340865842029 := congrArg (· + (2340865842029 : ℤ)) prefix_169607168
      _ = 782547901683004 := rfl
  have prefix_170131456 : primes (170131456 : ℤ) = 784901903666485 := by
    calc
      primes (170131456 : ℤ) = primes (169869312 : ℤ) + 2354001983481 := delta_170131456
      _ = (782547901683004 : ℤ) + 2354001983481 := congrArg (· + (2354001983481 : ℤ)) prefix_169869312
      _ = 784901903666485 := rfl
  have prefix_170393600 : primes (170393600 : ℤ) = 787262418689759 := by
    calc
      primes (170393600 : ℤ) = primes (170131456 : ℤ) + 2360515023274 := delta_170393600
      _ = (784901903666485 : ℤ) + 2360515023274 := congrArg (· + (2360515023274 : ℤ)) prefix_170131456
      _ = 787262418689759 := rfl
  have prefix_170655744 : primes (170655744 : ℤ) = 789613272337595 := by
    calc
      primes (170655744 : ℤ) = primes (170393600 : ℤ) + 2350853647836 := delta_170655744
      _ = (787262418689759 : ℤ) + 2350853647836 := congrArg (· + (2350853647836 : ℤ)) prefix_170393600
      _ = 789613272337595 := rfl
  have prefix_170917888 : primes (170917888 : ℤ) = 791965694827329 := by
    calc
      primes (170917888 : ℤ) = primes (170655744 : ℤ) + 2352422489734 := delta_170917888
      _ = (789613272337595 : ℤ) + 2352422489734 := congrArg (· + (2352422489734 : ℤ)) prefix_170655744
      _ = 791965694827329 := rfl
  have prefix_171180032 : primes (171180032 : ℤ) = 794352856935851 := by
    calc
      primes (171180032 : ℤ) = primes (170917888 : ℤ) + 2387162108522 := delta_171180032
      _ = (791965694827329 : ℤ) + 2387162108522 := congrArg (· + (2387162108522 : ℤ)) prefix_170917888
      _ = 794352856935851 := rfl
  have prefix_171442176 : primes (171442176 : ℤ) = 796728086583106 := by
    calc
      primes (171442176 : ℤ) = primes (171180032 : ℤ) + 2375229647255 := delta_171442176
      _ = (794352856935851 : ℤ) + 2375229647255 := congrArg (· + (2375229647255 : ℤ)) prefix_171180032
      _ = 796728086583106 := rfl
  have prefix_171704320 : primes (171704320 : ℤ) = 799088933842236 := by
    calc
      primes (171704320 : ℤ) = primes (171442176 : ℤ) + 2360847259130 := delta_171704320
      _ = (796728086583106 : ℤ) + 2360847259130 := congrArg (· + (2360847259130 : ℤ)) prefix_171442176
      _ = 799088933842236 := rfl
  have prefix_171966464 : primes (171966464 : ℤ) = 801472283365286 := by
    calc
      primes (171966464 : ℤ) = primes (171704320 : ℤ) + 2383349523050 := delta_171966464
      _ = (799088933842236 : ℤ) + 2383349523050 := congrArg (· + (2383349523050 : ℤ)) prefix_171704320
      _ = 801472283365286 := rfl
  have prefix_172228608 : primes (172228608 : ℤ) = 803844817134154 := by
    calc
      primes (172228608 : ℤ) = primes (171966464 : ℤ) + 2372533768868 := delta_172228608
      _ = (801472283365286 : ℤ) + 2372533768868 := congrArg (· + (2372533768868 : ℤ)) prefix_171966464
      _ = 803844817134154 := rfl
  have prefix_172490752 : primes (172490752 : ℤ) = 806232334639042 := by
    calc
      primes (172490752 : ℤ) = primes (172228608 : ℤ) + 2387517504888 := delta_172490752
      _ = (803844817134154 : ℤ) + 2387517504888 := congrArg (· + (2387517504888 : ℤ)) prefix_172228608
      _ = 806232334639042 := rfl
  have prefix_172752896 : primes (172752896 : ℤ) = 808617791591475 := by
    calc
      primes (172752896 : ℤ) = primes (172490752 : ℤ) + 2385456952433 := delta_172752896
      _ = (806232334639042 : ℤ) + 2385456952433 := congrArg (· + (2385456952433 : ℤ)) prefix_172490752
      _ = 808617791591475 := rfl
  have prefix_173015040 : primes (173015040 : ℤ) = 811004111787468 := by
    calc
      primes (173015040 : ℤ) = primes (172752896 : ℤ) + 2386320195993 := delta_173015040
      _ = (808617791591475 : ℤ) + 2386320195993 := congrArg (· + (2386320195993 : ℤ)) prefix_172752896
      _ = 811004111787468 := rfl
  have prefix_173277184 : primes (173277184 : ℤ) = 813392483637888 := by
    calc
      primes (173277184 : ℤ) = primes (173015040 : ℤ) + 2388371850420 := delta_173277184
      _ = (811004111787468 : ℤ) + 2388371850420 := congrArg (· + (2388371850420 : ℤ)) prefix_173015040
      _ = 813392483637888 := rfl
  have prefix_173297087 : primes (173297087 : ℤ) = 813577727542343 := by
    calc
      primes (173297087 : ℤ) = primes (173277184 : ℤ) + 185243904455 := delta_173297087
      _ = (813392483637888 : ℤ) + 185243904455 := congrArg (· + (185243904455 : ℤ)) prefix_173277184
      _ = 813577727542343 := rfl
  exact prefix_173297087

#print axioms endpoint

end OMA.S_mo_212985.BitSieve.Certified.Aggregate234FirstPart008
