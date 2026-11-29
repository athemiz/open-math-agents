"""Prepare independent Lean certificates and link them to the 2^26 anchor."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess

from aggregate234_generate import WIDTH, generate


START = 2**26
START_SUM = 128615914639624
FIRST_TARGET = 173297087


def prime_sum(executable, n, algorithm):
    result = subprocess.run([str(executable), str(n), algorithm, "--threads=1"],
                            check=True, capture_output=True, text=True)
    return int(result.stdout.strip().splitlines()[0])


def write_source(directory, module, source):
    data = source.encode("utf-8")
    name = module + ".lean"
    (directory / name).write_bytes(data)
    return {"module": module, "source": name, "sha256": sha256(data).hexdigest(),
            "size_bytes": len(data)}


def prepare(directory, executable, parts, literal):
    blocks = (FIRST_TARGET - START + WIDTH - 1) // WIDTH
    if not 1 <= parts <= blocks:
        raise ValueError("invalid number of parts")

    cuts = [START + (i * blocks // parts) * WIDTH for i in range(parts)] + [FIRST_TARGET]
    anchors = []
    for n in cuts:
        dr = prime_sum(executable, n, "--deleglise_rivat")
        lmo = prime_sum(executable, n, "--lmo")
        if dr != lmo:
            raise RuntimeError(f"the independent prime sums disagree at {n}")
        anchors.append(dr)
    if anchors[0] != START_SUM:
        raise RuntimeError("the checked endpoint at 2^26 disagrees with primesum")

    directory.mkdir(parents=True, exist_ok=True)
    records = []
    for i, (start, end, anchor, expected) in enumerate(zip(cuts, cuts[1:], anchors, anchors[1:]), 1):
        module = f"Aggregate234FirstPart{i:03d}"
        source, result, blocks_in_part = generate(start, end, anchor, literal, module)
        if result != expected:
            raise RuntimeError(f"the segmented sieve disagrees with the two prime sums at {end}")
        record = write_source(directory, module, source)
        records.append(dict(record, start=start, end=end, initial=anchor, result=result,
                            blocks=blocks_in_part))

    linker = "Aggregate234FirstEndpoint"
    body = ["import CertificadoAteDois26"] + [f"import {r['module']}" for r in records]
    body += ["", "open OMA.S_mo_212985.Progress", "",
             "namespace OMA.S_mo_212985.BitSieve.Certified", "",
             f"theorem aggregate_first_endpoint : primes ({FIRST_TARGET} : ℤ) = {anchors[-1]} := by",
             f"  have base : primes ({START} : ℤ) = {START_SUM} := SixtySevenMillion.checked_endpoint.1.symm"]
    previous = "base"
    for i, record in enumerate(records, 1):
        step = f"p{i}"
        body.append(f"  have {step} := {record['module']}.endpoint {previous}")
        previous = step
    body += [f"  exact {previous}", "", "#print axioms aggregate_first_endpoint", "",
             "end OMA.S_mo_212985.BitSieve.Certified", ""]
    link = write_source(directory, linker, "\n".join(body))

    manifest = {
        "bootstrap_module": "CertificadoAteDois26",
        "required_modules": ["SomaDaMascaraPrima", "TabelaParaSomasAgregadas"],
        "start": START, "end": FIRST_TARGET, "block_width": WIDTH, "literal_masks": literal,
        "anchors": [{"index": n, "deleglise_rivat": s, "lmo": s} for n, s in zip(cuts, anchors)],
        "independent_parts": records,
        "linked_endpoint": link,
    }
    path = directory / "manifest.json"
    path.write_bytes((json.dumps(manifest, indent=2) + "\n").encode("utf-8"))
    print(f"{parts} independent parts, {blocks} blocks, P({FIRST_TARGET})={anchors[-1]}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--primesum", type=Path, required=True)
    parser.add_argument("--parts", type=int, default=8)
    parser.add_argument("--literal", action="store_true")
    args = parser.parse_args()
    prepare(args.directory, args.primesum.resolve(strict=True), args.parts, args.literal)
