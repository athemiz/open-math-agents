"""Extend the certified second prime prefix with checked aggregate segments."""

import argparse
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path
import re

import aggregate234_generate as aggregate
from aggregate234_manifest import prime_sum, write_source
from make_aggregate_rows import literal, prime_list


START = 245_648_639
START_SUM = 1_604_393_495_162_324
END = 372_208_231
END_SUM = 3_603_539_176_047_851
PREVIOUS_SUM = 3_603_538_803_839_620
RADIUS = 19_300
WORK = Path(__file__).resolve().parent
ROWS_MODULE = "Legendre244ThirdRows"
ENDPOINT_MODULE = "Legendre244ThirdEndpoint"
BRACKET_MODULE = "Legendre244ThirdBracket"


def expanded_rows():
    text = (WORK / "TabelaParaSomasAgregadas.lean").read_text(encoding="utf-8")
    text = text.replace("AggregateRows", "Legendre244Rows")
    for old, new in [(16384, RADIUS), (16385, RADIUS + 1), (128, isqrt(RADIUS))]:
        text = re.sub(rf"\b{old}\b", str(new), text)
    for name, limit in [("trialDivisors", isqrt(RADIUS)), ("sievePrimes", RADIUS)]:
        pattern = rf"(private def {name} : List ℕ :=\s*)\[[^\]]*\]"
        text, count = re.subn(pattern, lambda m: m[1] + literal(prime_list(limit)), text)
        if count != 1:
            raise RuntimeError(f"could not localize {name} in the existing row template")
    return text


def bracket_source():
    source = (WORK / "aggregate240_second_endpoint/Aggregate240SecondBracket.lean").read_text(encoding="utf-8")
    replacements = {
        "Aggregate240SecondEndpoint": ENDPOINT_MODULE,
        "AggregateRows": "Legendre244Rows",
        "aggregate_second": "aggregate_third",
        "second_terminal_step": "third_terminal_step",
        "aggregate_first_endpoint": "aggregate_second_endpoint",
        "245648638": str(END - 1),
        "245648639": str(END),
        "1604393249513685": str(PREVIOUS_SUM),
        "1604393495162324": str(END_SUM),
    }
    for before, after in replacements.items():
        source = source.replace(before, after)
    return source


def prepare(directory, executable, parts, pilot_blocks):
    width = aggregate.WIDTH
    blocks = (END - START + width - 1) // width
    main = blocks - pilot_blocks
    if not 1 <= parts <= main or not 1 <= pilot_blocks < blocks:
        raise ValueError("invalid partition")
    cuts = [START + (i * main // parts) * width for i in range(parts + 1)] + [END]
    anchors = {}
    for index in cuts + [END - 1]:
        dr = prime_sum(executable, index, "--deleglise_rivat")
        lmo = prime_sum(executable, index, "--lmo")
        if dr != lmo:
            raise RuntimeError(f"DR and LMO disagree at {index}")
        anchors[index] = {"index": index, "deleglise_rivat": dr, "lmo": lmo}
    for index, expected in [(START, START_SUM), (END - 1, PREVIOUS_SUM), (END, END_SUM)]:
        if anchors[index]["lmo"] != expected:
            raise RuntimeError(f"unexpected sum at {index}")

    directory.mkdir(parents=True, exist_ok=True)
    rows = write_source(directory, ROWS_MODULE, expanded_rows())
    records = []
    # Use the established generator's range guard with the extended row radius.
    aggregate.RADIUS = RADIUS
    for part, (start, end) in enumerate(zip(cuts, cuts[1:]), 1):
        module = f"Legendre244ThirdPart{part:03d}"
        initial = anchors[start]["lmo"]
        source, result, count = aggregate.generate(start, end, initial, False, module)
        if result != anchors[end]["lmo"]:
            raise RuntimeError(f"segmented Eratosthenes sieve disagrees at {end}")
        source = source.replace("TabelaParaSomasAgregadas", ROWS_MODULE).replace("AggregateRows", "Legendre244Rows")
        record = write_source(directory, module, source)
        records.append(dict(record, start=start, end=end, initial=initial, result=result, blocks=count))

    body = ["import Aggregate240SecondEndpoint"] + [f"import {record['module']}" for record in records]
    body += ["", "open OMA.S_mo_212985.Progress", "", "namespace OMA.S_mo_212985.BitSieve.Certified", "",
             f"theorem aggregate_third_endpoint : primes ({END} : ℤ) = {END_SUM} := by"]
    previous = "aggregate_second_endpoint"
    for i, record in enumerate(records, 1):
        step = f"p{i}"
        body.append(f"  have {step} := {record['module']}.endpoint {previous}")
        previous = step
    body += [f"  exact {previous}", "", "#print axioms aggregate_third_endpoint", "",
             "end OMA.S_mo_212985.BitSieve.Certified", ""]
    endpoint = write_source(directory, ENDPOINT_MODULE, "\n".join(body))
    bracket = write_source(directory, BRACKET_MODULE, bracket_source())

    manifest = {"bootstrap": "Aggregate240SecondEndpoint", "start": START, "end": END, "radius": RADIUS,
                "block_width": width, "blocks": blocks, "sieve_rows": rows, "independent_parts": records,
                "linked_endpoint": endpoint, "bracket": bracket,
                "primesum_sha256": sha256(executable.read_bytes()).hexdigest(),
                "anchors": sorted(anchors.values(), key=lambda x: x["index"])}
    (directory / "manifest.json").write_bytes((json.dumps(manifest, indent=2) + "\n").encode("utf-8"))
    print(f"{len(records)} modules, {blocks} blocks, P({END})={END_SUM}, radius {RADIUS}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--primesum", type=Path, required=True)
    parser.add_argument("--parts", type=int, default=6)
    parser.add_argument("--pilot-blocks", type=int, default=4)
    args = parser.parse_args()
    prepare(args.directory, args.primesum.resolve(strict=True), args.parts, args.pilot_blocks)
