"""Generate checked small prime-prefix lookups for the exact Meissel correction."""

from argparse import ArgumentParser
from bisect import bisect_right
from itertools import accumulate
import json
from math import isqrt
from pathlib import Path

from aggregate234_generate import mask_literal, prime_block, sieve_primes
from aggregate234_manifest import write_source


BASE = 372_208_231
TARGET = 1_343_338_849
RADIUS = 1103
STRIDE = 128
BAND_SIZE = 262_144


def tactic():
    return ["open Lean Elab Tactic", "set_option maxHeartbeats 0", "set_option maxRecDepth 160000", "",
            'local elab "kernel_rfl" : tactic => do', "  let goal ← getMainGoal", "  match ← goal.getType with",
            "  | .app (.app (.app (.const ``Eq us) α) _) rhs =>", "    goal.assign (mkApp2 (mkConst ``Eq.refl us) α rhs)",
            "    replaceMainGoal []", '  | _ => throwError "expected equality"', ""]


def prepare(plan):
    needed = TARGET // (RADIUS + 1)
    end = RADIUS + ((needed - RADIUS + STRIDE - 1) // STRIDE) * STRIDE
    assert end + 1 <= (RADIUS + 1) ** 2
    enumerated = sieve_primes(end)
    sums = list(accumulate(enumerated, initial=0))
    prefix = lambda v: sums[bisect_right(enumerated, v)]
    trial = sieve_primes(RADIUS)
    records = []
    for i, a in enumerate(range(RADIUS, end, BAND_SIZE), 1):
        b = min(a + BAND_SIZE, end)
        width = b - a
        slots = width // STRIDE
        flags = prime_block(a + 1, b, trial)
        mask = mask_literal(flags)
        packed = sum(prefix(a + j * STRIDE) << (40 * j) for j in range(slots + 1))
        name = f"FourthSmallBand{i:03d}"
        lines = ["import FourthPrefixTable", "import FourthCubeRows", "", f"namespace {name}", "",
                 "open OMA.S_mo_212985.Progress OMA.S_mo_212985.BitSieve",
                 "open OMA.S_mo_212985.BitSieve.Certified.FourthCubeRows OMA.S_mo_212985.FourthPrefixTable", "",
                 *tactic(), f"def mask : ℕ := {mask}", f"private def packed : ℕ := {packed:#x}", "",
                 f"theorem mask_ok : mask = lowBits (compositeMask ({a}+1) (rows {width})) {width} := by kernel_rfl",
                 f"private theorem tested : check {a} {STRIDE} 7 {slots} mask packed = true := by kernel_rfl", "",
                 f"private theorem base_digit : (digit packed 0 : ℤ) = {prefix(a)} := by kernel_rfl", "",
                 f"def read (x : ℕ) : ℕ := value {a} {STRIDE} 7 mask packed x", "",
                 f"theorem correct (anchor : primes ({a} : ℤ) = {prefix(a)}) {{x : ℕ}} (lo : {a} ≤ x) (hi : x ≤ {b}) :",
                 "    primes (x : ℤ) = (read x : ℤ) :=",
                 f"  value_sound (rows_ok {width}) (by decide) (by decide) (by decide) mask_ok",
                 "    (by decide) (by decide) (by decide) (anchor.trans base_digit.symm) tested lo hi", "",
                 f"theorem endpoint (anchor : primes ({a} : ℤ) = {prefix(a)}) : primes ({b} : ℤ) = {prefix(b)} := by",
                 f"  have theorem' := correct anchor (x := {b}) (by decide) (by decide)",
                 f"  have value' : read {b} = {prefix(b)} := by kernel_rfl", "  rw [value'] at theorem'",
                 "  exact theorem'", "", "#print axioms correct", f"end {name}", ""]
        record = write_source(plan, name, "\n".join(lines))
        records.append(dict(record, start=a, end=b, start_sum=prefix(a), end_sum=prefix(b), slots=slots))
    lines = [*(f"import {item['module']}" for item in records), "import legendre244_anchors", "import FourthMeissel", "",
             "namespace OMA.S_mo_212985.FourthSmallPrefix", "",
             "open Progress FourthMeissel BitSieve BitSieve.Certified.FourthCubeRows", "",
             *tactic(), f"private theorem base : primes ({RADIUS} : ℤ) = {prefix(RADIUS)} := by",
             f"  have sum : LegendreSieve.Executable.primeSum {RADIUS} = {prefix(RADIUS)} := by kernel_rfl",
             f"  have original := LegendreSieve.Executable.progress_primes {RADIUS}",
             "  rw [sum] at original", "  exact original", "",
             "def read (x : ℕ) : ℕ :="]
    for i, row in enumerate(records):
        if i + 1 < len(records):
            lines.append(f"  if x ≤ {row['end']} then {row['module']}.read x else")
        else:
            lines.append(f"  {row['module']}.read x")
    lines += ["", f"theorem read_correct {{x : ℕ}} (lo : {RADIUS} ≤ x) (hi : x ≤ {end}) : read x = primePrefix x := by",
              "  have exact_value : primes (x : ℤ) = (read x : ℤ) := by"]
    name = "base"
    for i, row in enumerate(records[:-1], 1):
        lines.append(f"    have p{i} := {row['module']}.endpoint {name}")
        name = f"p{i}"
    lines += ["    unfold read"]
    indent = "    "
    name = "base"
    for i, row in enumerate(records, 1):
        if i < len(records):
            lines += [f"{indent}split", f"{indent}· exact {row['module']}.correct {name} (by omega) (by omega)",
                      f"{indent}· "]
            indent += "  "
            lines[-1] += f"skip"  # a focus marker before the next nested split
        else:
            lines.append(f"{indent}exact {row['module']}.correct {name} (by omega) (by omega)")
        name = f"p{i}"
    lines += ["  exact_mod_cast exact_value.symm.trans (cast_primePrefix x).symm", "", "#print axioms read_correct", "",
              "end OMA.S_mo_212985.FourthSmallPrefix", ""]
    small_prefix = write_source(plan, "FourthSmallPrefix", "\n".join(lines))
    def semi(v):
        return sum(p * (prefix(v // p) - prefix(p - 1)) for p in enumerated if RADIUS < p <= isqrt(v))
    result = {"radius": RADIUS, "stride": STRIDE, "bands": records, "prefix": small_prefix,
              "small_cap": end, "base": BASE, "target": TARGET, "semi_base": semi(BASE), "semi_target": semi(TARGET)}
    (plan / "small_manifest.json").write_bytes((json.dumps(result, indent=2) + "\n").encode())
    print(f"{len(records)} bands, need P({needed}), cap {end}, semiprimes {result['semi_base']} and {result['semi_target']}")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("plan", type=Path)
    args = parser.parse_args()
    prepare(args.plan)
