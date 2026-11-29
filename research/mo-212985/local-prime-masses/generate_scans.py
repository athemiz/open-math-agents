"""Check the four local windows with packed gaps and exact triangular tests."""

from math import isqrt
from pathlib import Path
import json
import sys


HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from aggregate234_generate import prime_block, sieve_primes
from aggregate234_manifest import write_source


ANCHORS = {"fifth": 83_556_903_381_372_525, "sixth": 208_955_345_334_060_646}
BLOCK = 8192
NAMESPACE = "OMA.S_mo_212985.LocalPrimeMasses"


def packed_gaps(base, primes):
    packed = 0
    previous = base
    for index, prime in enumerate(primes):
        gap = prime - previous - 1
        if not 0 <= gap < 512:
            raise ValueError(f"Gap at {prime} does not fit the proven decoder")
        packed |= gap << (9 * index)
        previous = prime
    return packed


def assert_not_triangular(value):
    discriminant = 8 * value + 1
    if isqrt(discriminant)**2 == discriminant:
        raise ValueError(f"Triangular prime prefix at {value}")


def generate():
    metadata = json.loads((HERE / "manifest.json").read_bytes())
    windows = {row["name"]: row for row in metadata["windows"]}
    width = metadata["window"]
    trial = sieve_primes(metadata["radius"])
    source = [f"""import LocalPrimeMasses
import LocalPrimeScanCore
import Lean.Elab.Tactic.Basic

namespace {NAMESPACE}

open Progress BitSieve BitSieve.Certified.LocalPrimeMassRows
open Lean Elab Tactic

set_option maxRecDepth 160000
set_option maxHeartbeats 0

local elab "gap_kernel_rfl" : tactic => do
  let goal ← getMainGoal
  match ← goal.getType with
  | .app (.app (.app (.const ``Eq universes) type) _) rhs =>
    goal.assign (mkApp2 (mkConst ``Eq.refl universes) type rhs)
    replaceMainGoal []
  | _ => throwError "expected an equality"

"""]
    glue = [f"""import LocalPrimeScans
import FifthUpper
import SixthUpper

namespace {NAMESPACE}

open Progress
"""]
    intervals = []
    for name, anchor in ANCHORS.items():
        left = windows[f"{name}_left"]
        right = windows[f"{name}_right"]
        start = left["first_exclusive"]
        lower = anchor - left["prime_mass"]
        upper = anchor + right["prime_mass"]
        assert_not_triangular(lower)
        subtotal = lower
        steps = []
        for row, last_sum in ((left, anchor), (right, upper)):
            a, b = (row[k] for k in ("first_exclusive", "last_inclusive"))
            ident = row["name"]
            flags = prime_block(a + 1, b, trial)
            for low in range(a, b, BLOCK):
                stop = min(low + BLOCK, b)
                primes = [q for q in range(low + 1, stop + 1) if flags[q - a - 1]]
                packed = packed_gaps(low, primes)
                previous_sum = subtotal
                for p in primes:
                    subtotal += p
                    assert_not_triangular(subtotal)
                step = f"step_{stop}"
                steps.append(step)
                source.append(f"""private def gaps_{stop} : ℕ := {packed:#x}

private theorem {step} (prior : Checked (windowOK {lower}) {low} {previous_sum}) :
    Checked (windowOK {lower}) {stop} {subtotal} := by
  have mask_eq :
      gapMask {len(primes)} gaps_{stop} = gapPrimeSlice {ident}_mask {low - a} {stop - low} := by
    gap_kernel_rfl
  exact extend_gap_segment (a := {a}) (offset := {low - a}) (k := {stop - low})
    (n := {len(primes)}) (packed := gaps_{stop}) (rows_ok {width}) (by decide) (by decide)
    (by decide) {ident}_mask_ok (by decide) prior mask_eq (gapSpan_le_of_mask mask_eq)
    (by gap_kernel_rfl)

""")
            assert subtotal == last_sum
        source.append(f"""theorem {name}_window_of_start (initial : primes ({start} : ℤ) = {lower}) :
    (integerSums ∩ primeSums) ∩ Set.Icc ({lower} : ℤ) ({upper} : ℤ) = ∅ := by
  have checked0 := window_seed (base := {start}) (lower := {lower}) initial (by gap_kernel_rfl)
""")
        for index, step in enumerate(steps, 1):
            source.append(f"  have checked{index} := {step} checked{index - 1}\n")
        source.append(f"""  exact no_triangular_prime_prefix_in_window checked{len(steps)} (by decide)

#print axioms {name}_window_of_start

""")
        intervals.append(dict(name=name, first_index=start, last_index=right["last_inclusive"],
                              first_value=lower, last_value=upper, center=anchor, blocks=len(steps)))
        glue.append(f"""
theorem {name}_no_triangular_prime_prefixes :
    (integerSums ∩ primeSums) ∩ Set.Icc ({lower} : ℤ) ({upper} : ℤ) = ∅ := by
  apply {name}_window_of_start
  have center := LowerFactors.Range.After{name.title()}.{name}_prime_sum
  have increment := {name}_left_exact
  omega

#print axioms {name}_no_triangular_prime_prefixes
""")
    source.append(f"end {NAMESPACE}\n")
    glue.append(f"\nend {NAMESPACE}\n")
    scan = write_source(HERE, "LocalPrimeScans", "".join(source))
    glued = write_source(HERE, "LocalPrimeWindows", "".join(glue))
    record = dict(block=BLOCK, intervals=intervals, modules=[scan, glued])
    (HERE / "scan_manifest.json").write_text(json.dumps(record, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(record, indent=2))


if __name__ == "__main__":
    generate()
