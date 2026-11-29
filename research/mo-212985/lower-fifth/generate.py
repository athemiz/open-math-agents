"""Generate the kernel-checkable lower factor bands through the fifth predecessor."""

from argparse import ArgumentParser
from hashlib import sha256
from json import dumps, loads
from math import isqrt
from os import environ
from pathlib import Path
import re
import sys
from time import perf_counter


HERE = Path(__file__).resolve().parent
STUDY = Path(environ.get("LOWER_FIFTH_STUDY", HERE.parents[1] / "outputs")).resolve()
sys.path.insert(0, str(STUDY))
from generate_lower_factor_certificate import NS, PROLOGUE, WIDTH, SLICE, guide_digit
from gerar_certificado_por_lacunas import encode_gaps
from gerar_janela_lean import composite_bits, flags_through
from gerar_prefixos_ate_dois26 import WindowFlags


START, END = 305_000_000, 419_791_180
START_SUM, END_SUM = 2_445_116_662_950_713, 4_555_414_934_306_181
PADDED_END = START + ((END - START + WIDTH - 1) // WIDTH) * WIDTH
RADIUS = isqrt(PADDED_END)
MACROS_PER_PART = 8
NAMESPACE = NS + ".Fifth"
TABLE = "TabelaDoQuintoLimiteInferior"
TABLE_NAMESPACE = ".Certified.FifthLowerRows"
FINAL = "LimiteInferiorQuintoEncontro"


def save(filename, source):
    data = source.encode("utf8")
    path = HERE / filename
    if not path.is_file() or path.read_bytes() != data:
        path.write_bytes(data)
    return sha256(data).hexdigest()


def write_rows():
    template = (STUDY / "TabelaParaSomasAgregadas.lean").read_text(encoding="utf8")
    template = template.replace(".Certified.AggregateRows", TABLE_NAMESPACE)
    replacements = {"128": str(isqrt(RADIUS)), "16384": str(RADIUS), "16385": str(RADIUS + 1)}
    template = re.sub(r"\b(128|16384|16385)\b", lambda match: replacements[match[1]], template)
    for field, limit in (("trialDivisors", isqrt(RADIUS)), ("sievePrimes", RADIUS)):
        primes = [q for q, flag in enumerate(flags_through(limit)) if flag]
        literal = ",\n  ".join(", ".join(map(str, primes[i:i+14]))
                              for i in range(0, len(primes), 14))
        template, count = re.subn(
            r"(private def " + field + r" : List ℕ :=\s*)\[[^\]]*\]",
            lambda match: match[1] + "[" + literal + "]", template,
        )
        assert count == 1
    return save(f"{TABLE}.lean", template)


def gap_guide(primes, b, e, total):
    digits = bytearray()
    candidates = 0
    last = b
    for prime in primes:
        digit, count = guide_digit(last, prime - last - 1, total)
        candidates += count
        digits.extend(digit.to_bytes(4, "little"))
        total += prime
        last = prime
    digit, count = guide_digit(last, e - last, total)
    digits.extend(digit.to_bytes(4, "little"))
    return int.from_bytes(digits, "little"), total, candidates + count


def make_part(number, begin, finish, initial, flags):
    name = f"QuintoLimiteInferiorParte{number:03d}"
    theorem = f"part{number:03d}"
    lines = [PROLOGUE.replace(NS, NAMESPACE)
             .replace("TabelaParaCemTrilhoes", TABLE)
             .replace(".Certified.HundredTrillion", TABLE_NAMESPACE)]
    finished_macros = []
    total = initial
    prime_count = factor_count = 0
    for a in range(begin, finish, WIDTH):
        macro = f"mask_{a}"
        lines += [
            f"private def {macro} : ℕ := {composite_bits(flags, a, a+WIDTH)}",
            f"private theorem {macro}_ok : {macro} = lowBits (compositeMask ({a}+1) rows) {WIDTH} := by kernel_rfl",
            "",
        ]
        completed = []
        macro_start_sum = total
        for b in range(a, min(a + WIDTH, finish), SLICE):
            e = min(b + SLICE, finish)
            primes = [n for n in range(b + 1, e + 1) if flags[n]]
            before = total
            guide, total, count = gap_guide(primes, b, e, total)
            prime_count += len(primes)
            factor_count += count
            completed.append(e)
            lines += [
                f"private def gaps_{e} : ℕ := 0x{encode_gaps(primes, b):x}",
                f"private def guide_{e} : ℕ := 0x{guide:x}",
                f"private theorem step_{e} (h : State {START} {b} {before}) : State {START} {e} {total} := by",
                f"  have bits : gapMask {len(primes)} gaps_{e} = gapPrimeSlice {macro} {b-a} {e-b} := by kernel_rfl",
                f"  exact extend (a:={a}) (offset:={b-a}) (k:={e-b}) (guide:=guide_{e})",
                f"    rows_ok (by decide) (by decide) (by decide) {macro}_ok (by decide) h bits (by kernel_rfl)",
                "",
            ]
        right = completed[-1]
        lines += [
            f"private theorem macro_{right} (h : State {START} {a} {macro_start_sum}) : State {START} {right} {total} := by",
            *[f"  have h := step_{e} h" for e in completed],
            "  exact h", "",
        ]
        finished_macros.append(right)
    lines += [
        f"theorem {theorem} (h : State {START} {begin} {initial}) : State {START} {finish} {total} := by",
        *[f"  have h := macro_{e} h" for e in finished_macros],
        "  exact h", "", f"end {NAMESPACE}", "",
    ]
    return {
        "module": name, "theorem": theorem, "start": begin, "end": finish, "initial": initial,
        "prime_sum": total, "primes": prime_count, "factor_candidates": factor_count,
        "sha256": save(f"{name}.lean", "\n".join(lines)),
    }


def write_final(parts):
    lines = ["import AncorasDoQuintoLimiteInferior",
             *[f"import {piece['module']}" for piece in parts],
             "", f"namespace {NAMESPACE}", "", "open Progress", "",
             "theorem checked_before_fifth : State 305000000 419791180 4555414934306181 := by",
             "  have h := start_at_305m",
             *[f"  have h := {piece['theorem']} h" for piece in parts],
             "  exact h", "",
             "theorem clear_before_fifth {b t : ℕ} (lo : 305000000 ≤ b) (hi : b ≤ 419791180)",
             "    (np : ¬b.Prime) : others (b : ℤ) ≠ total (t : ℤ) :=",
             "  clear_before_fifth_of_state checked_before_fifth lo hi np", "",
             "theorem fifth_lower_eq : others (419791181 : ℤ) = total (408795555 : ℤ) :=",
             "  fifth_lower_eq_of_state checked_before_fifth", "",
             "#print axioms checked_before_fifth", "#print axioms clear_before_fifth",
             "#print axioms fifth_lower_eq", "", f"end {NAMESPACE}", ""]
    return save(f"{FINAL}.lean", "\n".join(lines))


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--verify-manifest", type=Path)
    args = cli.parse_args()
    expected = loads(args.verify_manifest.read_bytes()) if args.verify_manifest else None
    assert __debug__ and PADDED_END + 1 <= (RADIUS + 1) ** 2 and START > RADIUS
    began = perf_counter()
    row_hash = write_rows()
    flags = WindowFlags(START + 1, PADDED_END)
    total = START_SUM
    parts = []
    step = MACROS_PER_PART * WIDTH
    for i, begin in enumerate(range(START, END, step), 1):
        part = make_part(i, begin, min(begin + step, END), total, flags)
        parts.append(part)
        total = part["prime_sum"]
        print(part["module"], part["end"], total, flush=True)
    assert total == END_SUM
    manifest = {
        "start": START, "end": END, "start_prime_sum": START_SUM, "end_prime_sum": total,
        "width": WIDTH, "radius": RADIUS, "padded_end": PADDED_END, "slice": SLICE,
        "rows_module": TABLE, "rows_sha256": row_hash,
        "final_module": FINAL, "final_sha256": write_final(parts),
        "primes": sum(p["primes"] for p in parts),
        "factor_candidates": sum(p["factor_candidates"] for p in parts),
        "parts": parts,
    }
    if expected is not None and manifest != expected:
        raise ValueError("Regenerated manifest differs from the reference.")
    save("manifest.json", dumps(manifest, indent=2) + "\n")
    print(f"Generation in {perf_counter() - began:.3f} seconds", flush=True)


if __name__ == "__main__":
    main()
