"""Extend the sixth Lean cutoff certificate using the existing factor encoder."""

from argparse import ArgumentParser
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from json import dumps, loads
from math import isqrt
from pathlib import Path


HERE = Path(__file__).resolve().parent
WORK = HERE.parents[1]
ANCHOR = 663_438_922
START = 663_471_690
START_SUM = 11_116_146_989_767_888
OLD_BOUND = 208_981_195_057_696_006
MILESTONE = 210_000_000_000_000_000
NAMESPACE = "OMA.S_mo_212985.LowerFactors.Range.AfterSixthExtension"


def load_encoder():
    path = WORK / "lower-sixth-range/generate.py"
    spec = spec_from_file_location("sixth_factor_encoder", path)
    encoder = module_from_spec(spec)
    spec.loader.exec_module(encoder)
    encoder.HERE = HERE
    encoder.START = ANCHOR
    encoder.NAMESPACE = NAMESPACE
    encoder.TABLE = "BeyondSixthRows"
    encoder.TABLE_NAMESPACE = ".Certified.BeyondSixthRows"
    return encoder


def write_coverage(encoder, parts, finish, prime_sum, bound):
    imports = "\n".join("import " + part["module"] for part in parts)
    steps = "\n".join("  have h := " + part["theorem"] + " h" for part in parts)
    source = f"""import AuditAfterSixthBlock
{imports}

namespace {NAMESPACE}

open Progress LowerBlockKernel

theorem checked_extension : State {ANCHOR} {finish} {prime_sum} := by
  have h := aggregate_scan
{steps}
  exact h

theorem singleton_through_extension :
    (integerSums ∩ nonprimeSums ∩ primeSums) ∩ Set.Iic ({bound} : ℤ) = {{28}} := by
  apply FifthBoundary.extend_over_clear_cutoffs SixthBoundary.singleton_after_sixth_block
    (by decide) (by decide) _ _ checked_extension
  · change others ({ANCHOR} : ℤ) ≤ {OLD_BOUND}
    have p := pilot_start.known
    have t := twice_total {ANCHOR}
    have c := partition ({ANCHOR} : ℤ)
    norm_num at p t
    omega
  · have mono := nonprimePrefixMonotone (show ({finish} : ℤ) ≤ {finish} + 1 by decide)
    have p := checked_extension.known
    have t := twice_total {finish}
    have c := partition ({finish} : ℤ)
    norm_num at p t
    change {bound} < others (({finish} : ℤ) + 1)
    omega

#print axioms checked_extension
#print axioms singleton_through_extension

end {NAMESPACE}
"""
    return encoder.save("BeyondSixthCoverage.lean", source)


def write_audit(encoder, bound):
    source = f"""import BeyondSixthCoverage

namespace {NAMESPACE}

open Progress

theorem certified_exact_bound :
    (integerSums ∩ nonprimeSums ∩ primeSums) ∩ Set.Iic ({bound} : ℤ) = {{28}} :=
  singleton_through_extension

theorem certified_milestone :
    (integerSums ∩ nonprimeSums ∩ primeSums) ∩ Set.Iic ({MILESTONE} : ℤ) = {{28}} := by
  ext x
  constructor
  · rintro ⟨hit, lower_bound⟩
    change x ≤ ({MILESTONE} : ℤ) at lower_bound
    have ordering : ({MILESTONE} : ℤ) ≤ {bound} := by decide
    have hx : x ∈ (integerSums ∩ nonprimeSums ∩ primeSums) ∩ Set.Iic ({bound} : ℤ) :=
      ⟨hit, le_trans lower_bound ordering⟩
    rwa [certified_exact_bound] at hx
  · intro hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact ⟨witness, by decide⟩

#print axioms certified_exact_bound
#print axioms certified_milestone

end {NAMESPACE}
"""
    return encoder.save("AuditBeyondSixthCoverage.lean", source)


def write_rounded(encoder, bound):
    index = (isqrt(8 * bound + 1) - 1) // 2
    lower = index * (index + 1) // 2
    upper = lower + index + 1
    assert lower <= bound < upper
    top = upper - 1
    source = f"""import AuditBeyondSixthCoverage
import PadTriangularWindows

namespace {NAMESPACE}

open Progress

/-- Move a checked upper bound to the integer before the next triangular value. -/
private theorem round_singleton {{old top n : ℤ}}
    (previous : (integerSums ∩ nonprimeSums ∩ primeSums) ∩ Set.Iic old = {{28}})
    (order : old ≤ top) (includes_witness : 28 ≤ top)
    (left : total n ≤ old) (right : top < total (n+1)) :
    (integerSums ∩ nonprimeSums ∩ primeSums) ∩ Set.Iic top = {{28}} := by
  have empty : (integerSums ∩ primeSums) ∩ Set.Icc (old + 1) old = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro x ⟨_, lower, upper⟩
    change old + 1 ≤ x at lower
    change x ≤ old at upper
    omega
  have gap := PrimePrefixWindows.pad_window (a := n) (b := n) empty (by omega) left
  have absent : (integerSums ∩ primeSums) ∩ Set.Icc (old + 1) top = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro x ⟨pair, lower, upper⟩
    change old + 1 ≤ x at lower
    change x ≤ top at upper
    have hx : x ∈ (integerSums ∩ primeSums) ∩ Set.Ioo (total n) (total (n+1)) :=
      ⟨pair, by omega, upper.trans_lt right⟩
    rw [gap] at hx
    exact hx
  exact PrimePrefixWindows.extend_singleton previous (le_refl _) includes_witness absent

theorem next_triangle_interval :
    total ({index} : ℤ) = {lower} ∧ total ({index} + 1 : ℤ) = {upper} := by
  have h := twice_total {index}
  have h' := twice_total {index + 1}
  norm_num at h h' ⊢
  constructor
  · omega
  · omega

theorem certified_rounded_bound :
    (integerSums ∩ nonprimeSums ∩ primeSums) ∩ Set.Iic ({top} : ℤ) = {{28}} := by
  refine round_singleton (n := {index}) certified_exact_bound ?_ ?_ ?_ ?_
  · decide
  · decide
  · rw [next_triangle_interval.1]
    decide
  · rw [next_triangle_interval.2]
    decide

#print axioms next_triangle_interval
#print axioms certified_rounded_bound

end {NAMESPACE}
"""
    digest = encoder.save("AuditBeyondSixthRounded.lean", source)
    metadata = {"module": "AuditBeyondSixthRounded", "source_sha256": digest,
                "unrounded_bound": bound, "triangular_index": index,
                "triangle_at_index": lower, "next_triangle": upper,
                "rounded_bound": top, "increase": top - bound}
    encoder.save("rounding_manifest.json", dumps(metadata, indent=2) + "\n")
    print(f"Triangular rounding to {top}, using T({index})={lower} and T({index+1})={upper}")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--rounding-only", action="store_true")
    args = parser.parse_args()
    encoder = load_encoder()
    if args.rounding_only:
        data = loads((HERE / "manifest.json").read_bytes())
        write_rounded(encoder, data["formal_bound"])
        return
    positions_per_part = 4 * encoder.WIDTH
    finish = START + 2 * positions_per_part
    encoder.RADIUS = isqrt(finish)
    if not START > encoder.RADIUS or not finish + 1 <= (encoder.RADIUS + 1)**2:
        raise ValueError("Invalid sieve radius")

    rows_hash = encoder.write_rows()
    flags = encoder.WindowFlags(START + 1, finish)
    prime_sum = START_SUM
    parts = []
    for number, begin in enumerate(range(START, finish, positions_per_part), 1):
        part = encoder.make_part(number, begin, begin + positions_per_part, prime_sum, flags)
        prime_sum = part["prime_sum"]
        parts.append(part)
        print(part["module"], part["end"], prime_sum, flush=True)
    # Keep the existing encoder's syntax and change only the generated module names.
    for part in parts:
        previous = HERE / (part["module"] + ".lean")
        part["module"] = part["module"].replace("SixthLower", "BeyondSixth")
        destination = HERE / (part["module"] + ".lean")
        previous.replace(destination)
        if sha256(destination.read_bytes()).hexdigest() != part["sha256"]:
            raise ValueError("Module checksum changed during generation")

    nonprime_sum = finish * (finish + 1) // 2 - prime_sum
    bound = nonprime_sum - 1
    if bound < MILESTONE:
        raise ValueError("The chosen cutoff does not reach the milestone")
    coverage_hash = write_coverage(encoder, parts, finish, prime_sum, bound)
    audit_hash = write_audit(encoder, bound)
    metadata = {
        "anchor": ANCHOR, "start_exclusive": START, "end_inclusive": finish,
        "start_prime_sum": START_SUM, "end_prime_sum": prime_sum,
        "end_nonprime_sum": nonprime_sum, "previous_formal_bound": OLD_BOUND,
        "formal_bound": bound, "milestone": MILESTONE, "sieve_radius": encoder.RADIUS,
        "primes": sum(part["primes"] for part in parts),
        "factor_candidates": sum(part["factor_candidates"] for part in parts), "parts": parts,
        "other_source_hashes": {
            encoder.TABLE: rows_hash, "BeyondSixthCoverage": coverage_hash,
            "AuditBeyondSixthCoverage": audit_hash,
        },
    }
    encoder.save("manifest.json", dumps(metadata, indent=2) + "\n")
    print(f"Cutoff {finish}; exact nonprime sum {nonprime_sum}; proposed closed bound {bound}")
    write_rounded(encoder, bound)


if __name__ == "__main__":
    main()
