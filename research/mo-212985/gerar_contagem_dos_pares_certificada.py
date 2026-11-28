"""Generate the Lean block certificates for the two coprime-pair parities."""
from argparse import ArgumentParser
from dataclasses import dataclass
from math import isqrt
from pathlib import Path


RAW_HEADER = '''import SomaDosParesEmBlocos

namespace OMA.S_mo_212985.TerminalParity

open Lean Elab Command
open scoped BigOperators

-- Use a proof of the form `Eq.refl result` directly. `addDecl` checks it in
-- the kernel, avoiding a second full evaluation by the term elaborator.
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

elab "check_masked_pair_block " name:ident n:num cap:num first:num width:num mask:num result:num : command => do
  let args := #[n, cap, first, width, mask].map (fun x => mkNatLit x.getNat)
  let lhs := mkAppN (mkConst ``maskedPairBlock) args
  let rhs := mkNatLit result.getNat
  let ty := mkApp3 (mkConst ``Eq [.succ .zero]) (mkConst ``Nat) lhs rhs
  let proof := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Nat) rhs
  let declName := (← getCurrNamespace) ++ name.getId
  liftCoreM <| addDecl (.thmDecl { name := declName, levelParams := [], type := ty, value := proof })
'''


HEADER = '''import AvaliacaoDosParesEmBlocos
import CertificadoDaMascaraQuadrada

namespace OMA.S_mo_212985.TerminalParity

open scoped BigOperators

set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option exponentiation.threshold 485137

attribute [local irreducible] squarefreePairBlock

private theorem checkedSlice {n cap first width mask result : ℕ}
    (hresult : maskedPairBlock n cap first width mask = result)
    (hfirst : 0 < first) (hslice : first - 1 + width ≤ 485137)
    (hsliceValue : (squareMask485137 / 2 ^ (first - 1)) % 2 ^ width = mask) :
    squarefreePairBlock n cap first width = result := by
  have hstart : 1 + (first - 1) = first := by omega
  have hmask : ∀ i < width, (!mask.testBit i) = decide (Squarefree (first + i)) := by
    intro i hi
    simpa only [squarefreeMaskBit, Nat.shiftRight_eq_div_pow, hsliceValue, hstart] using
      squarefreeMaskSliceBit_eq_decide squareMask485137_eq (by decide) (by decide) hslice hi
  exact (maskedPairBlock_eq n cap first width mask hmask).symm.trans hresult

private theorem checkedAppend {n cap first next leftWidth rightWidth width leftSum rightSum result : ℕ}
    (left : squarefreePairBlock n cap first leftWidth = leftSum)
    (right : squarefreePairBlock n cap next rightWidth = rightSum)
    (hnext : first + leftWidth = next) (hwidth : leftWidth + rightWidth = width)
    (hresult : leftSum + rightSum = result) : squarefreePairBlock n cap first width = result := by
  have hright : squarefreePairBlock n cap (first + leftWidth) rightWidth = rightSum := by
    rw [hnext]
    exact right
  simpa only [hwidth, hresult] using squarefreePairBlock_append left hright
'''


@dataclass(frozen=True)
class Block:
    first: int
    width: int
    mask: int
    value: int


def non_squarefree(cap):
    marked = bytearray(cap + 1)
    for d in range(2, isqrt(cap) + 1):
        square = d * d
        marked[square::square] = bytes([1]) * (cap // square)
    return marked


def blocks(n, cap, max_width=4096, division_budget=155000):
    marked = non_squarefree(cap)
    first = 1
    while first <= cap:
        width = mask = value = divisions = 0
        while first + width <= cap and width < max_width:
            d = first + width
            count = cap // d
            scheduled = 0 if marked[d] else count
            if width > 0 and divisions + scheduled > division_budget:
                break
            if marked[d]:
                mask |= 1 << width
            else:
                q = n // (d * d)
                value += sum(q // k for k in range(1, count + 1)) - count * (count + 1) // 2
                divisions += count
            width += 1
        assert width > 0
        yield Block(first, width, mask, value)
        first += width


def combine(n, cap, leaves, declarations):
    if len(leaves) == 1:
        return leaves[0]
    mid = len(leaves) // 2
    left, left_start, left_width, left_value = combine(n, cap, leaves[:mid], declarations)
    right, right_start, right_width, right_value = combine(n, cap, leaves[mid:], declarations)
    assert left_start + left_width == right_start
    width = left_width + right_width
    value = left_value + right_value
    name = f"combined_{n}_{left_start}_{width}"
    declarations.extend([
        f"private theorem {name} : squarefreePairBlock {n} {cap} {left_start} {width} = {value} :=",
        f"  checkedAppend {left} {right} rfl rfl rfl",
    ])
    return name, left_start, width, value


def render(n, parity):
    cap = isqrt(n)
    table = list(blocks(n, cap))
    value = sum(row.value for row in table)
    assert sum(row.width for row in table) == cap
    assert value % 2 == parity
    heading = f"\n-- {len(table)} blocks covering 1 through {cap} for N = {n}.\n"
    raw_declarations = [heading]
    declarations = [heading]
    leaves = []
    for i, row in enumerate(table):
        raw = f"raw_{n}_{i}"
        name = f"block_{n}_{i}"
        leaves.append((name, row.first, row.width, row.value))
        raw_declarations.append(
            f"check_masked_pair_block {raw} {n} {cap} {row.first} {row.width} {row.mask:#x} {row.value}",
        )
        declarations.extend([
            f"private theorem {name} : squarefreePairBlock {n} {cap} {row.first} {row.width} = {row.value} :=",
            f"  checkedSlice {raw} (by decide) (by decide) rfl",
        ])
    total, first, width, total_value = combine(n, cap, leaves, declarations)
    assert (first, width, total_value) == (1, cap, value)
    declarations.extend([
        f"\nprivate theorem total_{n} : squarefreePairBlock {n} {cap} 1 {cap} = {value} :=",
        f"  {total}",
        f"\ntheorem pair_count_{n}_zmod_two :",
        f"    (∑ a ∈ Finset.Icc 1 (Nat.sqrt {n}), ∑ b ∈ Finset.Ioc a ({n} / a),",
        f"      if a.Coprime b then (1 : ZMod 2) else 0) = {parity} := by",
        f"  have hsqrt : Nat.sqrt {n} = {cap} := (Nat.eq_sqrt.mpr (by decide)).symm",
        "  calc",
        f"    _ = (squarefreePairBlock {n} (Nat.sqrt {n}) 1 (Nat.sqrt {n}) : ZMod 2) :=",
        f"      coprime_pair_count_eq_squarefreePairBlock {n}",
        f"    _ = (squarefreePairBlock {n} {cap} 1 {cap} : ZMod 2) := by rw [hsqrt]",
        f"    _ = (({value} : ℕ) : ZMod 2) := congrArg (fun k : ℕ => (k : ZMod 2)) total_{n}",
        f"    _ = {parity} := (ZMod.natCast_eq_natCast_iff' {value} {parity} 2).mpr (by decide)",
    ])
    return "\n".join(raw_declarations), "\n".join(declarations)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--raw-output", type=Path)
    parser.add_argument("--small-only", action="store_true")
    args = parser.parse_args()
    domains = [(35872267, 0)]
    if not args.small_only:
        domains.append((235357947067, 1))
    rendered = [render(n, parity) for n, parity in domains]
    raw_output = args.raw_output or args.output.with_name("AvaliacaoDosParesEmBlocos.lean")
    raw_parts = [RAW_HEADER, *(raw for raw, _ in rendered), "\nend OMA.S_mo_212985.TerminalParity"]
    raw_output.write_text("\n".join(raw_parts) + "\n", encoding="utf-8")
    parts = [HEADER, *(proof for _, proof in rendered)]
    parts.append("\nend OMA.S_mo_212985.TerminalParity")
    for n, _ in domains:
        parts.append(f"#print axioms OMA.S_mo_212985.TerminalParity.pair_count_{n}_zmod_two")
    args.output.write_text("\n".join(parts) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
