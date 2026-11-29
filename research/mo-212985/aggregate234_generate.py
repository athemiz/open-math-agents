"""Generate kernel-checked weighted-mask blocks ending at a requested index."""

import argparse
from math import isqrt
from pathlib import Path


WIDTH = 262144
RADIUS = 16384


def sieve_primes(stop):
    flags = bytearray(b"\x01") * (stop + 1)
    flags[:2] = b"\0\0"
    for p in range(2, isqrt(stop) + 1):
        if flags[p]:
            flags[p*p::p] = bytes((stop - p*p) // p + 1)
    return [p for p in range(2, stop + 1) if flags[p]]


def prime_block(first, last, trial):
    flags = bytearray(b"\x01") * (last - first + 1)
    for p in trial:
        if p*p > last:
            break
        start = max(p*p, ((first + p - 1) // p) * p) - first
        if start < len(flags):
            flags[start::p] = bytes((len(flags) - 1 - start) // p + 1)
    return flags


def mask_literal(flags):
    packed = bytearray((len(flags) + 7) // 8)
    for i, prime in enumerate(flags):
        if not prime:
            packed[i // 8] |= 1 << (i % 8)
    return f"0x{int.from_bytes(packed, 'little'):x}"


def generate(start, end, initial, literal, namespace, macro_width=WIDTH, timing=False):
    if not 0 < macro_width <= WIDTH:
        raise ValueError("invalid macro width")
    if not RADIUS <= start < end:
        raise ValueError("invalid endpoint range")
    last_base = start + ((end - start - 1) // macro_width) * macro_width
    if last_base + 1 + WIDTH > (RADIUS + 1)**2:
        raise ValueError("the endpoint range does not fit the certified sieve rows")
    trial = sieve_primes(isqrt(last_base + WIDTH))
    lines = [
        "import SomaDaMascaraPrima", "import TabelaParaSomasAgregadas", "",
        f"namespace OMA.S_mo_212985.BitSieve.Certified.{namespace}", "",
        "open Progress AggregateRows", "open Lean Elab Tactic", "",
        "set_option maxRecDepth 160000", "set_option maxHeartbeats 0", "",
        'local elab "kernel_rfl" : tactic => do',
        "  let goal ← getMainGoal",
        "  match ← goal.getType with",
        "  | .app (.app (.app (.const ``Eq us) α) _) rhs =>",
        "    goal.assign (mkApp2 (mkConst ``Eq.refl us) α rhs)",
        "    replaceMainGoal []",
        '  | _ => throwError "expected an equality"', "",
    ]
    if timing:
        lines += [f'run_cmd do IO.println s!"start {start} ms {{← IO.monoMsNow}}"', ""]
    total = initial if initial is not None else 0
    blocks = []
    for a in range(start, end, macro_width):
        b = min(a + macro_width, end)
        width = b - a
        depth = (width - 1).bit_length()
        flags = prime_block(a + 1, b, trial)
        delta = sum(n for n, bit in enumerate(flags, a + 1) if bit)
        blocks.append((a, b, delta, total))
        total += delta
        if literal:
            full_flags = flags if width == WIDTH else prime_block(a + 1, a + WIDTH, trial)
            lines += [
                f"private def mask_{b} : ℕ := {mask_literal(full_flags)}",
                f"private theorem mask_{b}_ok : mask_{b} = "
                f"lowBits (compositeMask ({a}+1) rows) {WIDTH} := by kernel_rfl",
            ]
            macro = f"mask_{b}"
            macro_ok = f"mask_{b}_ok"
        else:
            macro = f"lowBits (compositeMask ({a}+1) rows) {WIDTH}"
            macro_ok = "(by rfl)"
        lines += [
            f"private theorem delta_{b} : primes ({b} : ℤ) = primes ({a} : ℤ) + {delta} :=",
            f"  aggregate_segment (a := {a}) (offset := 0) (k := {width}) (depth := {depth})",
            f"    (macroMask := {macro}) (subMask := lowBits ({macro}) {width})",
            f"    rows_ok (by decide) (by decide) (by decide) {macro_ok}",
            f"    (by decide) (by decide) (by simp only [Nat.shiftRight_zero]) (by kernel_rfl)",
            "",
        ]
        if timing:
            lines += [f'run_cmd do IO.println s!"block {b} ms {{← IO.monoMsNow}}"', ""]

    # The block equalities themselves have no anchor hypothesis. An anchor from an existing
    # module is needed only to turn their sum into an absolute prime sum at the final cutoff.
    if initial is None:
        lines += [f"theorem interval_sum : primes ({end} : ℤ) = primes ({start} : ℤ) + {total} := by"]
        lines.append("  rw [" + ", ".join(f"delta_{b}" for _, b, _, _ in reversed(blocks)) + "]")
        lines.append("  ring")
        theorem = "interval_sum"
    else:
        lines += [f"theorem endpoint (anchor : primes ({start} : ℤ) = {initial}) : primes ({end} : ℤ) = {total} := by"]
        previous = "anchor"
        for a, b, delta, subtotal in blocks:
            lines += [f"  have prefix_{b} : primes ({b} : ℤ) = {subtotal+delta} := by",
                      "    calc",
                      f"      primes ({b} : ℤ) = primes ({a} : ℤ) + {delta} := delta_{b}",
                      f"      _ = ({subtotal} : ℤ) + {delta} := congrArg (· + ({delta} : ℤ)) {previous}",
                      f"      _ = {subtotal+delta} := rfl"]
            previous = f"prefix_{b}"
        lines.append(f"  exact {previous}")
        theorem = "endpoint"
    lines += ["", f"#print axioms {theorem}", "",
              f"end OMA.S_mo_212985.BitSieve.Certified.{namespace}", ""]
    return "\n".join(lines), total, len(blocks)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", type=Path)
    parser.add_argument("--start", type=int, required=True)
    parser.add_argument("--end", type=int, required=True)
    parser.add_argument("--anchor", type=int)
    parser.add_argument("--literal", action="store_true")
    parser.add_argument("--width", type=int, default=WIDTH)
    parser.add_argument("--namespace", help="Lean namespace suffix. Default: output filename stem.")
    parser.add_argument("--timing", action="store_true", help="Print a timestamp after each checked block.")
    args = parser.parse_args()
    namespace = args.namespace or args.target.stem
    if not namespace.isidentifier() or namespace.startswith("_"):
        parser.error("namespace must be a Lean identifier")
    source, total, nblocks = generate(args.start, args.end, args.anchor, args.literal,
                                      namespace, args.width, args.timing)
    args.target.write_bytes(source.encode("utf-8"))
    print(f"{nblocks} blocks ending at {args.end}: {'total' if args.anchor is not None else 'change'} {total}")


if __name__ == "__main__":
    main()
