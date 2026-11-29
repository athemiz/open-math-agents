"""Split the numerical semiprime correction into small kernel reductions."""

from bisect import bisect_right
from itertools import accumulate
import json
from math import isqrt
from pathlib import Path
import sys

from aggregate234_generate import sieve_primes
from aggregate234_manifest import write_source
from fourth_prepare_small import RADIUS, TARGET, tactic


def sum_proof(steps):
    lines = []
    running = 0
    previous = None
    for a, b, mass, name in steps:
        if previous is None:
            lines.append(f"  have p{b} := {name}")
        else:
            lines += [f"  have p{b} : computed {steps[0][0]} {b} = {running + mass} :=",
                      f"    computed_join (b := {a}) (by decide) (by decide) {previous} {name} (by decide)"]
        running += mass
        previous = f"p{b}"
    return lines + [f"  exact {previous}"], running


def prepare(plan):
    small = json.loads((plan / "small_manifest.json").read_bytes())
    ps = sieve_primes(small["small_cap"])
    sums = list(accumulate(ps, initial=0))
    prefix = lambda v: sums[bisect_right(ps, v)]
    first, stop = RADIUS + 1, isqrt(TARGET) + 1
    width = 256
    cuts = [*range(first, stop, width), stop]
    deltas = []
    for a, b in zip(cuts, cuts[1:]):
        valid = ps[bisect_right(ps, a - 1):bisect_right(ps, b - 1)]
        value = sum(p * (prefix(TARGET // p) - prefix(p - 1)) for p in valid)
        deltas.append((a, b, value, f"c{b}"))
    parts = []
    for i in range(4):
        name = f"FourthSemiprimePart{i+1}"
        selected = deltas[i * len(deltas) // 4:(i + 1) * len(deltas) // 4]
        start, end = selected[0][0], selected[-1][1]
        lines = ["import FourthComputeSemiprimes", "", f"namespace {name}", "",
                 "open OMA.S_mo_212985.FourthMeissel", *tactic(),
                 'run_cmd do IO.println s!"semiprime part start {← IO.monoMsNow}"', ""]
        for a, b, v, c in selected:
            lines += [f"private theorem {c} : computed {a} {b} = {v} := by kernel_rfl", ""]
        body, total = sum_proof(selected)
        lines += [f"theorem checked : computed {start} {end} = {total} := by", *body,
                  "", 'run_cmd do IO.println s!"semiprime part end {← IO.monoMsNow}"', "",
                  "#print axioms checked", "", f"end {name}", ""]
        parts.append((start, end, total, f"{name}.checked"))
        write_source(plan, name, "\n".join(lines))
    body, total = sum_proof(parts)
    assert total == small["semi_target"]
    lines = [*(f"import FourthSemiprimePart{i}" for i in range(1, 5)), "",
             "namespace OMA.S_mo_212985.FourthMeissel", "",
             f"private theorem numeric : computed {first} {stop} = {total} := by", *body, "",
             f"theorem semiprimes_target : semiprimeSum {TARGET} {RADIUS} = {total} :=",
             "  computed_sound.symm.trans numeric", "", "#print axioms semiprimes_target", "",
             "end OMA.S_mo_212985.FourthMeissel", ""]
    write_source(plan, "FourthSemiprimeNumerics", "\n".join(lines))
    print(f"{len(deltas)} slices across 4 modules, exact correction candidate {total}")


if __name__ == "__main__":
    prepare(Path(sys.argv[1]))
