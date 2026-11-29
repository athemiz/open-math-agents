"""Generate a Lean extension of the certified first prime-sum endpoint."""

import argparse
from hashlib import sha256
import json
from pathlib import Path

from aggregate234_generate import WIDTH, generate
from aggregate234_manifest import prime_sum, write_source


START = 173297087
START_SUM = 813577727542343
END = 245648639
END_SUM = 1604393495162324
PREVIOUS_SUM = 1604393249513685


def prepare(directory, executable, parts):
    blocks = (END - START + WIDTH - 1) // WIDTH
    if not 1 <= parts <= blocks:
        raise ValueError("invalid number of parts")

    cuts = [START + (i * blocks // parts) * WIDTH for i in range(parts)] + [END]
    anchors = {}
    for index in cuts + [END - 1]:
        dr = prime_sum(executable, index, "--deleglise_rivat")
        lmo = prime_sum(executable, index, "--lmo")
        if dr != lmo:
            raise RuntimeError(f"prime-summing algorithms disagree at {index}")
        anchors[index] = {"index": index, "deleglise_rivat": dr, "lmo": lmo}
    for index, expected in [(START, START_SUM), (END - 1, PREVIOUS_SUM), (END, END_SUM)]:
        if anchors[index]["lmo"] != expected:
            raise RuntimeError(f"unexpected prime sum at {index}")

    directory.mkdir(parents=True, exist_ok=True)
    records = []
    for i, (start, end) in enumerate(zip(cuts, cuts[1:]), 1):
        initial = anchors[start]["lmo"]
        expected = anchors[end]["lmo"]
        module = f"Aggregate240SecondPart{i:03d}"
        source, result, count = generate(start, end, initial, False, module)
        if result != expected:
            raise RuntimeError(f"the segmented sieve disagrees with both prime sums at {end}")
        record = write_source(directory, module, source)
        records.append(dict(record, start=start, end=end, initial=initial, result=result, blocks=count))

    body = ["import Aggregate234FirstEndpoint"] + [f"import {r['module']}" for r in records]
    body += ["", "open OMA.S_mo_212985.Progress", "",
             "namespace OMA.S_mo_212985.BitSieve.Certified", "",
             f"theorem aggregate_second_endpoint : primes ({END} : ℤ) = {END_SUM} := by"]
    previous = "aggregate_first_endpoint"
    for i, record in enumerate(records, 1):
        step = f"p{i}"
        body.append(f"  have {step} := {record['module']}.endpoint {previous}")
        previous = step
    body += [f"  exact {previous}", "", "#print axioms aggregate_second_endpoint", "",
             "end OMA.S_mo_212985.BitSieve.Certified", ""]
    endpoint = write_source(directory, "Aggregate240SecondEndpoint", "\n".join(body))

    manifest = {
        "bootstrap_module": "Aggregate234FirstEndpoint",
        "required_modules": ["SomaDaMascaraPrima", "TabelaParaSomasAgregadas"],
        "start": START, "end": END, "block_width": WIDTH, "literal_masks": False,
        "start_sum": START_SUM, "end_sum": END_SUM, "previous_sum": PREVIOUS_SUM,
        "primesum_sha256": sha256(executable.read_bytes()).hexdigest(),
        "anchors": sorted(anchors.values(), key=lambda x: x["index"]),
        "independent_parts": records,
        "linked_endpoint": endpoint,
    }
    (directory / "manifest.json").write_bytes((json.dumps(manifest, indent=2) + "\n").encode("utf-8"))
    print(f"{parts} independent parts, {blocks} blocks, P({END})={END_SUM}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--primesum", type=Path, required=True)
    parser.add_argument("--parts", type=int, default=6)
    args = parser.parse_args()
    prepare(args.directory, args.primesum.resolve(strict=True), args.parts)
