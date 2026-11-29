"""Regenerate the fourth lower interval using certified prime-gap factor bands."""

from argparse import ArgumentParser
from hashlib import sha256
from json import dumps
from math import isqrt
from os import environ
from pathlib import Path
import re
import sys
from time import perf_counter

HERE = Path(__file__).resolve().parent
STUDY = Path(environ.get("LOWER_FOURTH_STUDY", HERE.parents[1] / "outputs")).resolve()
sys.path.insert(0, str(STUDY))
from generate_lower_factor_certificate import NS, PROLOGUE, WIDTH, SLICE, guide_digit
from gerar_certificado_por_lacunas import encode_gaps
from gerar_janela_lean import composite_bits, flags_through
from gerar_prefixos_ate_dois26 import WindowFlags


RADIUS = 17_465
BEFORE = (100_000_000, 304_770_374, 279_209_790_387_276, "Pre")
AFTER = (304_770_375, 304_999_999, 2_441_520_842_299_055, "Post")
NAMESPACE = NS + ".Fourth"


def write_rows():
    template = (STUDY / "TabelaParaSomasAgregadas.lean").read_text(encoding="utf8")
    template = template.replace(".Certified.AggregateRows", ".Certified.FourthLowerRows")
    template = re.sub(
        r"\b(128|16384|16385)\b",
        lambda match: {"128": str(isqrt(RADIUS)), "16384": str(RADIUS),
                       "16385": str(RADIUS + 1)}[match[1]], template,
    )
    for field, limit in (("trialDivisors", isqrt(RADIUS)), ("sievePrimes", RADIUS)):
        primes = [p for p, flag in enumerate(flags_through(limit)) if flag]
        source = ",\n  ".join(", ".join(map(str, primes[i:i+14]))
                              for i in range(0, len(primes), 14))
        template, count = re.subn(
            r"(private def " + field + r" : List ℕ :=\s*)\[[^\]]*\]",
            lambda match: match[1] + "[" + source + "]", template,
        )
        assert count == 1
    return write("TabelaDoQuartoLimiteInferior.lean", template)


def write(filename, source):
    data = source.encode("utf8")
    destination = HERE / filename
    if not destination.is_file() or destination.read_bytes() != data:
        destination.write_bytes(data)
    return sha256(data).hexdigest()


def make_parts(region, macros_per_part, slice_width, partial):
    start, end, initial_sum, label = region
    if partial:
        end = min(end, start + partial * WIDTH)
    assert WIDTH % slice_width == 0
    whole_end = start + ((end - start + WIDTH - 1) // WIDTH) * WIDTH
    assert whole_end + 1 <= (RADIUS + 1) ** 2
    flags = WindowFlags(start + 1, whole_end)
    source = PROLOGUE.replace(NS, NAMESPACE)
    source = source.replace("TabelaParaCemTrilhoes", "TabelaDoQuartoLimiteInferior")
    source = source.replace(".Certified.HundredTrillion", ".Certified.FourthLowerRows")
    total = initial_sum
    summaries = []
    for part, begin in enumerate(range(start, end, macros_per_part * WIDTH), 1):
        finish = min(begin + macros_per_part * WIDTH, end)
        initial = total
        prime_count = tested = 0
        name = f"QuartoLimiteInferior{label}{part:03d}"
        lines = [source]
        highs = []
        for a in range(begin, finish, WIDTH):
            macro = f"mask_{a}"
            lines += [
                f"private def {macro} : ℕ := {composite_bits(flags, a, a+WIDTH)}",
                f"private theorem {macro}_ok : {macro} = lowBits (compositeMask ({a}+1) rows) {WIDTH} := by kernel_rfl",
                "",
            ]
            steps = []
            start_sum = total
            for b in range(a, min(a + WIDTH, finish), slice_width):
                e = min(b + slice_width, finish)
                primes = [n for n in range(b + 1, e + 1) if flags[n]]
                digits = bytearray()
                pos = b
                previous = total
                for prime in primes:
                    digit, number = guide_digit(pos, prime - pos - 1, total)
                    tested += number
                    digits.extend(digit.to_bytes(4, "little"))
                    pos = prime
                    total += prime
                digit, number = guide_digit(pos, e - pos, total)
                tested += number
                digits.extend(digit.to_bytes(4, "little"))
                prime_count += len(primes)
                steps.append(e)
                lines += [
                    f"private def gaps_{e} : ℕ := 0x{encode_gaps(primes, b):x}",
                    f"private def guide_{e} : ℕ := 0x{int.from_bytes(digits, 'little'):x}",
                    f"private theorem step_{e} (old : State {start} {b} {previous}) : State {start} {e} {total} := by",
                    f"  have bits : gapMask {len(primes)} gaps_{e} = gapPrimeSlice {macro} {b-a} {e-b} := by kernel_rfl",
                    f"  exact extend (a:={a}) (offset:={b-a}) (k:={e-b}) (guide:=guide_{e})",
                    f"    rows_ok (by decide) (by decide) (by decide) {macro}_ok (by decide) old bits (by kernel_rfl)",
                    "",
                ]
            right = steps[-1]
            lines += [
                f"private theorem region_{right} (old : State {start} {a} {start_sum}) : State {start} {right} {total} := by",
                *[f"  have old := step_{e} old" for e in steps],
                "  exact old", "",
            ]
            highs.append(right)
        lines += [
            f"theorem {label.lower()}{part:03d} (old : State {start} {begin} {initial}) : State {start} {finish} {total} := by",
            *[f"  have old := region_{right} old" for right in highs],
            "  exact old", "", f"end {NAMESPACE}", "",
        ]
        digest = write(f"{name}.lean", "\n".join(lines))
        summaries.append({
            "module": name, "theorem": f"{label.lower()}{part:03d}", "start": begin,
            "end": finish, "initial": initial, "prime_sum": total, "primes": prime_count,
            "factor_candidates": tested, "sha256": digest,
        })
        print(name, finish, total, flush=True)
    return {
        "start": start, "end": end, "start_prime_sum": initial_sum, "end_prime_sum": total,
        "primes": sum(part["primes"] for part in summaries),
        "factor_candidates": sum(part["factor_candidates"] for part in summaries),
        "parts": summaries,
    }


def write_final(pre, post):
    lines = ["import AncorasDoQuartoLimiteInferior",
             *[f"import {item['module']}" for item in pre["parts"] + post["parts"]],
             "", f"namespace {NAMESPACE}", "", "open Progress", ""]
    for label, data, seed in (
        ("before", pre, "start_at_hundred_million"),
        ("after", post, "start_at_fourth checked_before_fourth"),
    ):
        lines += [
            f"theorem checked_{label}_fourth :",
            f"    State {data['start']} {data['end']} {data['end_prime_sum']} := by",
            f"  have h := {seed}",
            *[f"  have h := {item['theorem']} h" for item in data["parts"]],
            "  exact h", "",
        ]
    lines += [
        "theorem fourth_lower_eq : others (304770375 : ℤ) = total (296651209 : ℤ) :=",
        "  fourth_lower_of_state checked_before_fourth", "",
        "theorem checked_through_305m : State 304770375 305000000 2445116662950713 :=",
        "  extend_through_305m checked_after_fourth", "",
        "theorem classify_fourth_lower_interval {b t : ℕ}",
        "    (low : 100000000 ≤ b) (high : b ≤ 305000000) (np : ¬b.Prime) :",
        "    others (b : ℤ) = total (t : ℤ) ↔ b = 304770375 ∧ t = 296651209 :=",
        "  classify_of_states checked_before_fourth checked_after_fourth low high np", "",
        "theorem classify_fourth_lower_all_cuts {b t : ℕ}",
        "    (low : 100000000 ≤ b) (high : b ≤ 305000000) :",
        "    others (b : ℤ) = total (t : ℤ) ↔ b = 304770375 ∧ t = 296651209 :=",
        "  classify_all_cuts_of_states checked_before_fourth checked_after_fourth low high", "",
        "#print axioms checked_before_fourth",
        "#print axioms checked_after_fourth",
        "#print axioms fourth_lower_eq",
        "#print axioms classify_fourth_lower_interval",
        "#print axioms classify_fourth_lower_all_cuts",
        "", f"end {NAMESPACE}", "",
    ]
    return write("LimiteInferiorQuartoEncontro.lean", "\n".join(lines))


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--macros-per-part", type=int, default=8)
    cli.add_argument("--slice", type=int, default=SLICE)
    cli.add_argument("--preview", type=int, default=0, metavar="MACROS")
    args = cli.parse_args()
    assert __debug__ and args.macros_per_part > 0 and args.slice > 0 and args.preview >= 0
    start = perf_counter()
    rows_sha256 = write_rows()
    pre = make_parts(BEFORE, args.macros_per_part, args.slice, args.preview)
    post = make_parts(AFTER, args.macros_per_part, args.slice, 0)
    manifest = {"radius": RADIUS, "width": WIDTH, "slice": args.slice,
                "rows_sha256": rows_sha256, "pre": pre, "post": post}
    if not args.preview:
        manifest["final_sha256"] = write_final(pre, post)
    write("preview_manifest.json" if args.preview else "manifest.json",
          dumps(manifest, indent=2) + "\n")
    print(f"Generation in {perf_counter() - start:.3f} s", flush=True)


if __name__ == "__main__":
    main()
