"""Continue the kernel-certified upper prime range through 2**26."""

from argparse import ArgumentParser
from hashlib import sha256
from json import dumps
from math import isqrt
from pathlib import Path
import sys


SCRIPT_DIR = Path(__file__).resolve().parent
if not (SCRIPT_DIR / "gerar_faixa_cem_trilhoes.py").exists():
    sys.path.insert(0, str(SCRIPT_DIR.parent / "outputs"))
from gerar_faixa_cem_trilhoes import PROLOGUE, WIDTH, emit_region
from gerar_janela_lean import flags_through


BASE = 60_030_976
START_SUM = 103_572_246_995_362
LIMIT = 2**26
PART_SIZES = (4, 7, 8, 8)
NAMESPACE = "OMA.S_mo_212985.BitSieve.Certified.SixtySevenMillion"
OLD_NAMESPACE = "OMA.S_mo_212985.BitSieve.Certified.HundredTrillion"


class WindowFlags:
    def __init__(self, first, last):
        self.first = first
        self.values = bytearray(b"\x01") * (last-first+1)
        base = flags_through(isqrt(last))
        for p in range(2, len(base)):
            if base[p]:
                initial = max(p*p, ((first+p-1)//p)*p)
                self.values[initial-first::p] = bytes((last-initial)//p+1)

    def __getitem__(self, index):
        return self.values[index-self.first]


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    destination = parser.parse_args().directory
    destination.mkdir(exist_ok=True, parents=True)
    assert BASE + sum(PART_SIZES)*WIDTH == LIMIT and LIMIT+1 <= (8192+1)**2
    flags = WindowFlags(BASE+1, LIMIT)
    start = BASE
    total = START_SUM
    parts = []

    for index, size in enumerate(PART_SIZES, 1):
        part = f"PrefixosAteDois26Parte{index}"
        end = start + size*WIDTH
        initial = total
        count = 0
        prologue = PROLOGUE.replace(OLD_NAMESPACE, NAMESPACE).replace(
            "open OMA.S_mo_212985.Progress OMA.S_mo_212985.BitSieve",
            "open OMA.S_mo_212985.Progress OMA.S_mo_212985.BitSieve "
            "OMA.S_mo_212985.BitSieve.Certified.HundredTrillion")
        lines = [prologue]
        for base in range(start, end, WIDTH):
            total, added = emit_region(lines, flags, base, total)
            count += added
        lines += [
            f"theorem part{index} (h : Checked allowedByResidues {start} {initial}) :",
            f"    Checked allowedByResidues {end} {total} := by",
        ]
        lines += [f"  have h := region_{high} h" for high in range(start+WIDTH, end+1, WIDTH)]
        lines += ["  exact h", "", f"end {NAMESPACE}", ""]
        data = "\n".join(lines).encode()
        (destination / f"{part}.lean").write_bytes(data)
        parts.append({"module": part, "start_exclusive": start, "end_inclusive": end,
                      "start_prime_sum": initial, "end_prime_sum": total,
                      "new_primes": count, "sha256": sha256(data).hexdigest()})
        print(part, start, end, count, total, flush=True)
        start = end

    (destination / "generated_manifest.json").write_text(dumps({
        "start_exclusive": BASE, "end_inclusive": LIMIT, "anchor_prime_sum": START_SUM,
        "end_prime_sum": total, "new_primes": sum(item["new_primes"] for item in parts),
        "width": WIDTH, "certified_base_prime_limit": 8192, "parts": parts,
    }, indent=2)+"\n", encoding="utf-8")


if __name__ == "__main__":
    main()
