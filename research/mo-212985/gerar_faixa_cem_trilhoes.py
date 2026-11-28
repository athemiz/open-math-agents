"""Generate the six independent Lean implications through the original 10^14 search."""

from math import isqrt
from pathlib import Path
import sys

from gerar_certificado_por_lacunas import encode_gaps
from gerar_janela_lean import composite_bits, flags_through


BASE = 2**24
INITIAL_SUM = 8_729_068_693_022
WIDTH = 262_144
END = 229 * WIDTH
NAMESPACE = "OMA.S_mo_212985.BitSieve.Certified.HundredTrillion"

PROLOGUE = """import TabelaParaCemTrilhoes
import PrefixosPorLacunas
import QuadradosPorRestos

namespace OMA.S_mo_212985.BitSieve.Certified.HundredTrillion
open OMA.S_mo_212985.Progress OMA.S_mo_212985.BitSieve

set_option maxRecDepth 160000
set_option maxHeartbeats 0

open Lean Elab Tactic
local elab "kernel_rfl" : tactic => do
  let goal ← getMainGoal
  match ← goal.getType with
  | .app (.app (.app (.const ``Eq us) α) _) rhs =>
    goal.assign (mkApp2 (mkConst ``Eq.refl us) α rhs)
    replaceMainGoal []
  | _ => throwError "expected an equality"
"""


def emit_region(lines, flags, start, total):
    high = start + WIDTH
    macro = f"mask_{start}"
    lines.extend([
        f"private def {macro} : ℕ := {composite_bits(flags, start, high)}",
        f"private theorem {macro}_ok : {macro} = lowBits (compositeMask ({start}+1) rows) {WIDTH} := by kernel_rfl",
        "",
    ])
    term = "prior"
    initial = total
    count = 0
    for low in range(start, high, 8192):
        last = low + 8192
        primes = [q for q in range(low + 1, last + 1) if flags[q]]
        previous = total
        for p in primes:
            total += p
            if isqrt(8 * total + 1)**2 == 8 * total + 1:
                raise RuntimeError(f"Additional triangular prime prefix at {p}: {total}")
        count += len(primes)
        n = len(primes)
        packed = f"gaps_{last}"
        lines.extend([
            f"private def {packed} : ℕ := 0x{encode_gaps(primes, low):x}",
            f"private theorem step_{last} (prior : Checked allowedByResidues {low} {previous}) :",
            f"    Checked allowedByResidues {last} {total} := by",
            f"  have eqBits : gapMask {n} {packed} = gapPrimeSlice {macro} {low-start} 8192 := by kernel_rfl",
            f"  exact extend_gap_segment (a := {start}) (offset := {low-start}) (k := 8192)",
            f"    (n := {n}) (packed := {packed}) rows_ok (by decide) (by decide) (by decide)",
            f"    {macro}_ok (by decide) prior eqBits (gapSpan_le_of_mask eqBits) (by kernel_rfl)",
            "",
        ])
        term = f"step_{last} ({term})"
    lines += [
        f"private theorem region_{high} (prior : Checked allowedByResidues {start} {initial}) :",
        f"    Checked allowedByResidues {high} {total} :=",
        f"  {term}", "",
    ]
    return total, count


def main(folder):
    folder.mkdir(parents=True, exist_ok=True)
    flags = flags_through(END)
    total = INITIAL_SUM
    starts = range(BASE, END, 32 * WIDTH)
    parts = []
    for part, first in enumerate(starts, 1):
        name = f"CemTrilhoesParte{part}"
        last = min(first + 32 * WIDTH, END)
        initial = total
        count = 0
        lines = [PROLOGUE]
        for start in range(first, last, WIDTH):
            total, added = emit_region(lines, flags, start, total)
            count += added
        lines += [
            f"theorem part{part} (h : Checked allowedByResidues {first} {initial}) :",
            f"    Checked allowedByResidues {last} {total} := by",
        ]
        for high in range(first + WIDTH, last + 1, WIDTH):
            lines.append(f"  have h := region_{high} h")
        lines += ["  exact h", "", f"end {NAMESPACE}", ""]
        (folder / (name + ".lean")).write_bytes("\n".join(lines).encode())
        parts.append(name)
        print(name, first, last, count, total, flush=True)
    assert total >= 100_000_000_000_000
    lines = ["import CertificadoDezesseis"] + [f"import {m}" for m in parts]
    lines += [
        "", f"namespace {NAMESPACE}",
        "open OMA.S_mo_212985.Progress OMA.S_mo_212985.BitSieve", "",
        "private theorem tests : allowedByResidues = allowed := funext allowedByResidues_eq",
        "",
        f"theorem checked_endpoint : Checked allowed {END} {total} := by",
        f"  have h : Checked allowedByResidues {BASE} {INITIAL_SUM} := by",
        "    rw [tests]", "    exact Sixteen.checked_endpoint",
    ]
    lines += [f"  have h := part{i} h" for i in range(1, len(parts) + 1)]
    lines += [
        "  simpa only [tests] using h", "",
        "open Lean Elab Tactic",
        'local elab "known_bracket" : tactic => do',
        "  let env ← getEnv",
        "  let name := `OMA.S_mo_212985.BitSieve.Certified.checked_343100",
        "  let mods := [`CertificadoQuatro, `work.CertificadoQuatro, `outputs.CertificadoQuatro]",
        "  let possible := mods.map (fun m => mkPrivateNameCore m name)",
        '  let some anchor := possible.find? env.contains | throwError "missing bracket"',
        "  let goal ← getMainGoal", "  goal.assign (mkConst anchor)", "  replaceMainGoal []", "",
        "private theorem bracket : Checked allowed 343100 4811907078 := by known_bracket", "",
        "theorem closed_range (x : ℤ) (mem : x ∈ integerSums ∩ nonprimeSums ∩ primeSums)",
        f"    (upper : x ≤ {total}) : x = 28 :=",
        f"  uniqueness_of_prefixes {END} {total} checked_endpoint.1 checked_endpoint.2 bracket.1 x mem upper",
        "",
        "theorem original_search_range (x : ℤ) (mem : x ∈ integerSums ∩ nonprimeSums ∩ primeSums)",
        "    (upper : x ≤ 100000000000000) : x = 28 := closed_range x mem (by omega)", "",
        "#print axioms closed_range", "#print axioms original_search_range", "", f"end {NAMESPACE}", "",
    ]
    (folder / "CertificadoCemTrilhoes.lean").write_bytes("\n".join(lines).encode())


if __name__ == "__main__":
    main(Path(sys.argv[1]) if len(sys.argv) > 1 else Path.cwd())
