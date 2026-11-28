"""Generate a kernel-checkable triangular prime-prefix certificate above 2^23."""

from argparse import ArgumentParser
from math import isqrt
from pathlib import Path

from gerar_janela_lean import composite_bits, flags_through


BASE = 2**23
INITIAL_SUM = 2_280_311_678_414
MACRO_WIDTH = 262_144


def encode_gaps(primes, base):
    """Encode the count of composite positions before each prime in base 512."""
    fields = []
    previous = base
    for prime in primes:
        gap = prime - previous - 1
        if not 0 <= gap < 512:
            raise ValueError(f"Gap at {prime} exceeds encoding")
        fields.append(gap)
        previous = prime
    code = 0
    for field in reversed(fields):
        code = (code << 9) + field
    return code


def generate(target, end, width):
    if not BASE < end <= 4097**2 - 1 or not 1 <= width <= MACRO_WIDTH:
        raise ValueError("Endpoint or block width outside the certified bounds")
    flags = flags_through(end)
    root = isqrt(end)
    lines = [
        "import CertificadoOito", "import PrefixosPorLacunas", "import QuadradosPorRestos", "",
        "namespace OMA.S_mo_212985.BitSieve.Certified.Sixteen", "",
        "open OMA.S_mo_212985.Progress OMA.S_mo_212985.BitSieve", "",
        "set_option maxRecDepth 160000", "set_option maxHeartbeats 0", "",
        "open Lean Elab Tactic",
        'local elab "kernel_rfl" : tactic => do',
        "  let goal ← getMainGoal",
        "  match ← goal.getType with",
        "  | .app (.app (.app (.const ``Eq us) α) _) rhs =>",
        "    goal.assign (mkApp2 (mkConst ``Eq.refl us) α rhs)",
        "    replaceMainGoal []",
        '  | _ => throwError "expected an equality"', "",
        'local elab "bracket_checkpoint" : tactic => do',
        "  let env ← getEnv",
        "  let name := `OMA.S_mo_212985.BitSieve.Certified.checked_343100",
        "  let names := [`CertificadoQuatro, `work.CertificadoQuatro, `outputs.CertificadoQuatro].map",
        "    (fun modName => mkPrivateNameCore modName name)",
        '  let some anchor := names.find? env.contains | throwError "missing nonprime bracket checkpoint"',
        "  let goal ← getMainGoal", "  goal.assign (mkConst anchor)", "  replaceMainGoal []", "",
        "private theorem bracket : Checked allowed 343100 4811907078 := by bracket_checkpoint", "",
        "private theorem tests : allowedByResidues = allowed := funext allowedByResidues_eq",
        f"private def sievePrimes : List ℕ := [{','.join(str(q) for q in range(2,root+1) if flags[q])}]",
        f"private theorem sievePrimes_ok : sievePrimes = primesThrough {root} := by",
        "  rw [← rapidPrimesThrough_eq (by decide)]", "  kernel_rfl", "",
    ]
    total = INITIAL_SUM
    prime_count = 0
    region_names = []
    tables = set()
    for a in range(BASE, end, MACRO_WIDTH):
        high = min(a+MACRO_WIDTH, end)
        size = high-a
        table = f"rows_{size}"
        if size not in tables:
            lines.extend([
                f"private def {table} := rowTable {size} sievePrimes",
                f"private theorem {table}_ok : {table} = rowTable {size} (primesThrough {root}) :=",
                f"  congrArg (rowTable {size}) sievePrimes_ok", "",
            ])
            tables.add(size)
        macro = f"macro_{a}"
        lines.extend([
            f"private def {macro} : ℕ := {composite_bits(flags, a, high)}",
            f"private theorem {macro}_ok : {macro} = lowBits (compositeMask ({a}+1) {table}) {size} := by kernel_rfl", "",
        ])
        region_initial = total
        steps = []
        for low in range(a, high, width):
            last = min(low+width, high)
            primes = [q for q in range(low+1,last+1) if flags[q]]
            start = total
            for p in primes:
                total += p
                if isqrt(8*total+1)**2 == 8*total+1:
                    raise RuntimeError(f"Triangular prefix at {p}, sum {total}")
            prime_count += len(primes)
            packed = f"packed_{last}"
            step = f"step_{last}"
            lines.extend([
                f"private def {packed} : ℕ := 0x{encode_gaps(primes, low):x}",
                f"private theorem {step} (prior : Checked allowedByResidues {low} {start}) :",
                f"    Checked allowedByResidues {last} {total} := by",
                f"  have mask_eq : gapMask {len(primes)} {packed} = gapPrimeSlice {macro} {low-a} {last-low} := by kernel_rfl",
                f"  exact extend_gap_segment (a := {a}) (offset := {low-a}) (k := {last-low})",
                f"    (n := {len(primes)}) (packed := {packed}) {table}_ok (by decide)",
                f"    (by decide) (by decide) {macro}_ok (by decide) prior",
                "    mask_eq (gapSpan_le_of_mask mask_eq) (by kernel_rfl)", "",
            ])
            steps.append(step)
        region = f"region_{high}"
        term = 'prior'
        for step in steps:
            term = f'{step} ({term})'
        lines.extend([
            f"private theorem {region} (prior : Checked allowedByResidues {a} {region_initial}) :",
            f"    Checked allowedByResidues {high} {total} :=", f"  {term}", "",
        ])
        region_names.append(region)
    lines.extend([
        f"theorem checked_endpoint : Checked allowed {end} {total} := by",
        f"  have h : Checked allowedByResidues {BASE} {INITIAL_SUM} := by",
        "    rw [tests]", "    exact Eight.checked_endpoint",
    ])
    for region in region_names:
        lines.append(f"  have h := {region} h")
    lines.extend([
        "  simpa only [tests] using h", "",
        "/-- The intersection of the three official sets in the certified value range. -/",
        f"theorem closed_range (x : ℤ) (mem : x ∈ integerSums ∩ nonprimeSums ∩ primeSums)",
        f"    (upper : x ≤ {total}) : x = 28 :=",
        f"  uniqueness_of_prefixes {end} {total} checked_endpoint.1 checked_endpoint.2 bracket.1 x mem upper",
        "", "#print axioms closed_range", "",
        "end OMA.S_mo_212985.BitSieve.Certified.Sixteen",
    ])
    target.write_text("\n".join(lines) + "\n", encoding="utf8")
    print(f"{prime_count} additional primes, inclusive P({end}) = {total}, {target.stat().st_size} bytes")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("target", type=Path)
    parser.add_argument("--end", type=int, default=2**24)
    parser.add_argument("--block", type=int, default=8192)
    args = parser.parse_args()
    generate(args.target, args.end, args.block)
