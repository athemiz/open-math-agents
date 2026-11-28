"""Generate a Lean certificate using checked sieve segments and prime-prefix sums."""

import argparse
from math import isqrt
from pathlib import Path


def flags_through(n):
    flags = bytearray([1]) * (n+1)
    flags[:2] = bytes(2)
    for p in range(2, isqrt(n)+1):
        if flags[p]:
            flags[p*p::p] = bytes((n-p*p)//p+1)
    return flags


def composite_bits(flags, a, b):
    # Pack eight consecutive positions per byte. Bit zero denotes a+1.
    data = bytearray((b-a+7)//8)
    for j in range(b-a):
        if not flags[a+1+j]:
            data[j//8] |= 1 << (j%8)
    return f"0x{int.from_bytes(data,'little'):x}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", type=Path)
    parser.add_argument("--end", type=int, required=True)
    parser.add_argument("--block", type=int, default=512)
    parser.add_argument("--large", type=int, default=262144)
    parser.add_argument("--reverse", action="store_true", help="Check prime bits in decreasing order.")
    parser.add_argument("--extend-quatro", action="store_true", help="Start from the checked CertificadoQuatro endpoint.")
    args = parser.parse_args()
    if not (4096 <= args.end <= 4097**2-1 and 1 <= args.block <= args.large <= 262144):
        raise ValueError("Endpoint or block width outside the certified configuration.")
    if args.extend_quatro and args.end <= 4194304:
        raise ValueError("The extended endpoint must exceed 4194304.")
    flags = flags_through(args.end)
    checked_block = "extend_binary_segment" if args.reverse else "extend_segment"
    first_import = "import PrimosDaMascara" if args.reverse else "import SegmentosDaMascara"
    namespace = "OMA.S_mo_212985.BitSieve.Certified"
    if args.extend_quatro:
        namespace += ".Eight"
    imports = ["import CertificadoQuatro"] if args.extend_quatro else [first_import, "import UnicidadeDaJanela"]
    lines = imports + ["", f"namespace {namespace}", "",
             "open OMA.S_mo_212985.Progress OMA.S_mo_212985.BitSieve", "",
             "set_option maxRecDepth 160000", "set_option maxHeartbeats 0", "",
             "-- Construct reflexivity at the expected numerical result. The kernel must",
             "-- reduce the other side to the same term when checking the declaration.",
             "open Lean Elab Tactic",
             'local elab "kernel_rfl" : tactic => do',
             "  let goal ← getMainGoal",
             "  match ← goal.getType with",
             "  | .app (.app (.app (.const ``Eq us) α) _) rhs =>",
             "    goal.assign (mkApp2 (mkConst ``Eq.refl us) α rhs)",
             "    replaceMainGoal []",
             '  | _ => throwError "expected an equality"', ""]
    if args.extend_quatro:
        start, total = 4194304, 596946687124
        bracket = "previous_bracket"
        stages = [(isqrt(args.end), args.large, args.end)]
        lines += ["-- Reuse the exact types of the endpoint and bracket already verified in CertificadoQuatro.",
                  "-- Older build commands derived the private module name from its source directory.",
                  'local elab "previous_anchor" suffix:ident : tactic => do',
                  "  let env ← getEnv",
                  "  let name := `OMA.S_mo_212985.BitSieve.Certified ++ suffix.getId",
                  "  let names := [`CertificadoQuatro, `work.CertificadoQuatro, `outputs.CertificadoQuatro].map",
                  "    (fun modName => mkPrivateNameCore modName name)",
                  "  let some anchor := names.find? env.contains | throwError \"missing CertificadoQuatro anchor {name}\"",
                  "  let goal ← getMainGoal",
                  "  goal.assign (mkConst anchor)",
                  "  replaceMainGoal []", "",
                  f"private theorem initial : Checked allowed {start} {total} := by",
                  f"  previous_anchor checked_{start}", "",
                  f"private theorem {bracket} : Checked allowed 343100 4811907078 := by",
                  "  previous_anchor checked_343100", ""]
    else:
        start, total = 64, 501
        bracket = "checked_343100"
        stages = [(64, 4032, 4096), (4096, args.large, args.end)]
        lines += ["private theorem initial : Checked allowed 64 501 := by",
             "  have hs : (501 : ℤ) = primes (64 : ℕ) := by decide +kernel",
             "  refine ⟨hs, fun n hn => ?_⟩",
             "  have sub : primes (n : ℤ) ≤ primes (64 : ℤ) := by",
             "    unfold primes",
             "    apply Finset.sum_le_sum_of_subset_of_nonneg",
             "    · intro k h",
             "      obtain ⟨mem,hp⟩ := Finset.mem_filter.mp h",
             "      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp mem).1,",
             "        le_trans (Finset.mem_Icc.mp mem).2 (by exact_mod_cast hn)⟩, hp⟩",
             "    · intro k h _",
             "      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).1",
             "      omega",
             "  rw [show primes (64 : ℤ) = 501 from hs.symm] at sub",
             "  apply decide_eq_true", "  exact Or.inl (by omega)", ""]
    prev = "initial"
    for root, big_width, end in stages:
        if start == end:
            continue
        qs = ",".join(str(p) for p in range(2,root+1) if flags[p])
        lines += [f"private def primes_{root} : List ℕ := [{qs}]",
                  f"private theorem primes_{root}_ok : primes_{root} = primesThrough {root} := by",
                  "  rw [← rapidPrimesThrough_eq (by decide)]", "  kernel_rfl", ""]
        tables = set()
        while start < end:
            a, b = start, min(end,start+big_width)
            w = b-a
            if w not in tables:
                table = f"rows_{root}_{w}"
                lines += [f"private def {table} := rowTable {w} primes_{root}",
                          f"private theorem {table}_ok : {table} = rowTable {w} (primesThrough {root}) :=",
                          f"  congrArg (rowTable {w}) primes_{root}_ok", ""]
                tables.add(w)
            table = f"rows_{root}_{w}"
            macro = f"whole_{a}"
            lines += [f"private def {macro} : ℕ := {composite_bits(flags,a,b)}",
                      f"private theorem {macro}_bits : {macro} = lowBits (compositeMask ({a}+1) {table}) {w} := by kernel_rfl",""]
            stops = [special for special in [343100] if a < special < b] + [b]
            for stop in stops:
                while start < stop:
                    last = min(start+args.block,stop)
                    total += sum(p for p in range(start+1,last+1) if flags[p])
                    mask = f"bits_{last}"
                    lines += [f"private def {mask} : ℕ := {composite_bits(flags,start,last)}",
                              f"private theorem checked_{last} : Checked allowed {last} {total} :=",
                              f"  {checked_block} (a := {a}) (offset := {start-a}) (k := {last-start}) (subMask := {mask})",
                              f"    {table}_ok (by decide) (by decide) (by decide) {macro}_bits",
                              f"    (by decide) {prev} (by kernel_rfl) (by kernel_rfl)",""]
                    prev=f"checked_{last}"
                    start=last
    if args.end >= 343100:
        if args.extend_quatro:
            lines += ["/-- Kernel-checked endpoint for a subsequent extension. -/",
                      f"theorem checked_endpoint : Checked allowed {args.end} {total} := {prev}", ""]
            prev = "checked_endpoint"
        lines += [f"/-- Includes the upper endpoint P({args.end}). -/",
                  "theorem closed_range (x : ℤ) (mem : x ∈ integerSums ∩ nonprimeSums ∩ primeSums)",
                  f"    (upper : x ≤ {total}) : x = 28 :=",
                  f"  uniqueness_of_prefixes {args.end} {total} {prev}.1 {prev}.2 {bracket}.1 x mem upper",
                  "", "#print axioms closed_range"]
    lines += ["",f"end {namespace}",""]
    # Match the line endings of the source checked by Lean on every platform.
    args.target.write_bytes("\r\n".join(lines).encode("utf8"))
    print(f"p <= {args.end}, P(p) <= {total}, {args.target.stat().st_size:,} bytes")


if __name__ == "__main__":
    main()
