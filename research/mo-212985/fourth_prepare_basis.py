"""Specialize the checked row proof and generalize the verified mask mass to any predicate."""

import argparse
from math import isqrt
from pathlib import Path
import re

from make_aggregate_rows import literal, prime_list


WORK = Path(__file__).resolve().parent


def row_source(radius, namespace):
    text = (WORK / "TabelaParaSomasAgregadas.lean").read_text(encoding="utf-8")
    text = text.replace("AggregateRows", namespace)
    for before, after in ((16384, radius), (16385, radius + 1), (128, isqrt(radius))):
        text = re.sub(rf"\b{before}\b", str(after), text)
    for name, limit in (("trialDivisors", isqrt(radius)), ("sievePrimes", radius)):
        pattern = rf"(private def {name} : List ℕ :=\s*)\[[^\]]*\]"
        text, matches = re.subn(pattern, lambda m: m[1] + literal(prime_list(limit)), text)
        if matches != 1:
            raise RuntimeError(f"could not locate {name}")
    start = text.index("/-- The rows")
    finish = text.index("end OMA.", start)
    text = text[:start] + (
        f"def rows (width : ℕ) : List (ℕ × ℕ) := rowTable width sievePrimes\n\n"
        f"theorem rows_ok (width : ℕ) : rows width = rowTable width (primesThrough {radius}) :=\n"
        f"  congrArg (rowTable width) sievePrimes_ok\n\n") + text[finish:]
    return text


def weight_source():
    text = (WORK / "SomaDaMascaraPrima.lean").read_text(encoding="utf-8")
    stop = text.index("private theorem primes_step")
    text = text[:stop].replace("namespace OMA.S_mo_212985.BitSieve\n", "namespace OMA.S_mo_212985.BitSieve.FourthWeights\n")
    begin = text.index("private theorem primeMaskWeight_eq_sum")
    generalized = text[begin:].replace("private theorem primeMaskWeight_eq_sum {base width depth composite : ℕ}",
        "theorem maskWeight_eq_sum {base width depth composite : ℕ}\n    {keep : ℕ → Prop} [DecidablePred keep]")
    generalized = generalized.replace("(base+1+i).Prime", "keep (base+1+i)")
    return (text[:begin] + generalized + "end OMA.S_mo_212985.BitSieve.FourthWeights\n\n"
        "#print axioms OMA.S_mo_212985.BitSieve.FourthWeights.maskWeight_eq_sum\n")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("directory", type=Path)
    group = p.add_mutually_exclusive_group()
    group.add_argument("--full", action="store_true", help="Generate the conventional radius-36700 rows.")
    group.add_argument("--cube", action="store_true", help="Generate radius-1103 rows for the Meissel split.")
    args = p.parse_args()
    args.directory.mkdir(parents=True, exist_ok=True)
    if args.full:
        (args.directory / "FourthFullRows.lean").write_bytes(row_source(36700, "FourthFullRows").encode())
    elif args.cube:
        (args.directory / "FourthCubeRows.lean").write_bytes(row_source(1103, "FourthCubeRows").encode())
    else:
        (args.directory / "FourthRoughRows.lean").write_bytes(row_source(4096, "FourthRoughRows").encode())
        (args.directory / "FourthGeneralMaskWeight.lean").write_bytes(weight_source().encode())


if __name__ == "__main__":
    main()
