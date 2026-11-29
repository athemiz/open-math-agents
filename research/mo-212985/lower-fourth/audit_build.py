"""Check continuity, artifacts and kernel exit records for the lower certificate."""

from argparse import ArgumentParser
from hashlib import sha256
from json import dumps, loads
from pathlib import Path
from statistics import median
import re


HERE = Path(__file__).resolve().parent
MATCH = re.compile(r"elapsed=([0-9.,]+)s sha256=([0-9a-fA-F]+) exit=([0-9]+)\b")


def inspect(module, expected=None):
    source = HERE / f"{module}.lean"
    digest = sha256(source.read_bytes()).hexdigest()
    if expected is not None and expected != digest:
        raise ValueError(f"source hash mismatch for {module}")
    log = HERE / f"{module}.log"
    reports = MATCH.findall(log.read_text(encoding="utf8")) if log.is_file() else []
    valid = [(float(seconds.replace(",", ".")), code) for seconds, logged, code in reports
             if logged.lower() == digest]
    obj = HERE / f"{module}.olean"
    result = {"module": module, "source_sha256": digest,
              "complete": bool(valid and valid[-1][1] == "0" and obj.is_file())}
    if result["complete"]:
        result.update(
            elapsed_seconds=valid[-1][0], object_bytes=obj.stat().st_size,
            object_sha256=sha256(obj.read_bytes()).hexdigest(),
        )
    return result


def classification_axioms(theorem):
    report = HERE / "AuditarLimiteInferiorQuarto.log"
    contents = report.read_text(encoding="utf8") if report.is_file() else ""
    hit = re.search(re.escape(theorem) + r"' depends on axioms: \[([^\]]+)\]", contents)
    if not hit:
        raise ValueError("the fresh import must print the classification's axioms")
    axioms = [item.strip() for item in hit[1].split(",")]
    if set(axioms) != {"propext", "Classical.choice", "Quot.sound"}:
        raise ValueError(f"unexpected classification axioms {axioms}")
    return axioms


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--require-complete", action="store_true")
    cli.add_argument("--output", type=Path)
    args = cli.parse_args()
    manifest = loads((HERE / "manifest.json").read_text(encoding="utf8"))
    modules = [inspect("TabelaDoQuartoLimiteInferior", manifest["rows_sha256"])]
    for area in ("pre", "post"):
        section = manifest[area]
        cut, total = section["start"], section["start_prime_sum"]
        for part in section["parts"]:
            if part["start"] != cut or part["initial"] != total or part["end"] <= cut:
                raise AssertionError(f"inconsistent partition at {part['module']}")
            modules.append(inspect(part["module"], part["sha256"]))
            cut, total = part["end"], part["prime_sum"]
        if cut != section["end"] or total != section["end_prime_sum"]:
            raise AssertionError(f"{area} endpoint mismatch")
        for name in ("primes", "factor_candidates"):
            if section[name] != sum(part[name] for part in section["parts"]):
                raise AssertionError(f"{area} mismatched total for {name}")
    modules.extend([
        inspect("AncorasDoQuartoLimiteInferior"),
        inspect("LimiteInferiorQuartoEncontro", manifest["final_sha256"]),
        inspect("AuditarLimiteInferiorQuarto"),
    ])
    durations = [m["elapsed_seconds"] for m in modules if m["complete"]]
    summary = {
        "compiled": len(durations), "expected": len(modules),
        "complete": len(durations) == len(modules),
        "total_module_seconds": round(sum(durations), 3),
        "median_module_seconds": median(durations) if durations else None,
    }
    if summary["complete"]:
        summary["classification_axioms"] = {
            name: classification_axioms(name) for name in (
                "classify_fourth_lower_interval", "classify_fourth_lower_all_cuts")
        }
    if args.output:
        args.output.write_text(dumps({**summary, "modules": modules}, indent=2) + "\n",
                               encoding="utf8")
    print(dumps(summary))
    if args.require_complete and not summary["complete"]:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
