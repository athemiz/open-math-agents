"""Generate four exact prime-sum increments without computing the prefixes."""

from math import isqrt
from pathlib import Path
import json
import sys


HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from aggregate234_generate import mask_literal, prime_block, sieve_primes
from aggregate234_manifest import write_source
from fourth_prepare_basis import row_source


WINDOW = 131_072
COUNT_BOUND = 5_000
ENDPOINTS = {"fifth": 1_865_955_979, "sixth": 2_983_842_709}
RADIUS = isqrt(max(ENDPOINTS.values()) + WINDOW)
NAMESPACE = "OMA.S_mo_212985.LocalPrimeMasses"


def generate():
    rows = write_source(HERE, "LocalPrimeMassRows", row_source(RADIUS, "LocalPrimeMassRows"))
    trial = sieve_primes(RADIUS)
    lines = [f"""import SomaDaMascaraPrima
import LocalPrimeMassRows
import Lean.Elab.Tactic.Basic

namespace {NAMESPACE}

open Progress BitSieve BitSieve.Certified.LocalPrimeMassRows
open Lean Elab Tactic

set_option maxRecDepth 160000
set_option maxHeartbeats 0

local elab "mass_kernel_rfl" : tactic => do
  let goal ← getMainGoal
  match ← goal.getType with
  | .app (.app (.app (.const ``Eq universes) type) _) rhs =>
    goal.assign (mkApp2 (mkConst ``Eq.refl universes) type rhs)
    replaceMainGoal []
  | _ => throwError "expected an equality"

"""]
    windows = []
    for name, p in ENDPOINTS.items():
        for side, a, b in (("left", p - WINDOW, p), ("right", p, p + WINDOW)):
            ident = f"{name}_{side}"
            flags = prime_block(a + 1, b, trial)
            weight = sum(n for n, bit in enumerate(flags, a + 1) if bit)
            count = sum(flags)
            assert count >= COUNT_BOUND and weight > COUNT_BOUND * b
            assert a + 1 + WINDOW <= (RADIUS + 1)**2
            windows.append(dict(name=ident, first_exclusive=a, last_inclusive=b,
                                prime_count=count, prime_mass=weight))
            lines.append(f"""def {ident}_mask : ℕ := {mask_literal(flags)}

theorem {ident}_mask_ok :
    {ident}_mask = lowBits (compositeMask ({a} + 1) (rows {WINDOW})) {WINDOW} := by
  mass_kernel_rfl

theorem {ident}_exact : primes ({b} : ℤ) = primes ({a} : ℤ) + {weight} :=
  aggregate_segment (a := {a}) (offset := 0) (k := {WINDOW}) (depth := 17)
    (macroMask := {ident}_mask) (subMask := lowBits {ident}_mask {WINDOW})
    (rows_ok {WINDOW}) (by decide) (by decide) (by decide) {ident}_mask_ok
    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by mass_kernel_rfl)

""")
        lines.append(f"""theorem {name}_mass_bounds :
    {COUNT_BOUND} * ({p} - {WINDOW} : ℤ) ≤
        primes ({p} : ℤ) - primes ({p} - {WINDOW} : ℤ) ∧
    {COUNT_BOUND} * ({p} : ℤ) ≤
        primes ({p} + {WINDOW} : ℤ) - primes ({p} : ℤ) := by
  constructor
  · norm_num
    have mass := {name}_left_exact
    omega
  · norm_num
    have mass := {name}_right_exact
    omega

#print axioms {name}_left_exact
#print axioms {name}_right_exact
#print axioms {name}_mass_bounds

""")
    lines.append(f"end {NAMESPACE}\n")
    masses = write_source(HERE, "LocalPrimeMasses", "".join(lines))
    record = dict(radius=RADIUS, window=WINDOW, count_bound=COUNT_BOUND, windows=windows,
                  modules=[rows, masses])
    (HERE / "manifest.json").write_text(json.dumps(record, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(record, indent=2))


if __name__ == "__main__":
    generate()
