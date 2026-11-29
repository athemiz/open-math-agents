"""Check the build logs and write the Lean certificate's provenance record."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess


CERTIFIED = "OMA.S_mo_212985.BitSieve.Certified"
RANGE = "OMA.S_mo_212985.LowerFactors.Range"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def record(directory, lean, mathlib):
    parts_log = (directory / "parts_build.log").read_text(encoding="utf-8-sig")
    final_log = (directory / "final_build.log").read_text(encoding="utf-8-sig")
    logs = parts_log + "\n" + final_log
    manifest_path = directory / "manifest.json"
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    paths_root = directory.parent

    def digest(path):
        return {"path": path.relative_to(paths_root).as_posix(), "sha256": sha256(path.read_bytes()).hexdigest()}

    part_modules = [entry["module"] for entry in manifest["independent_parts"]]
    final_modules = [manifest["linked_endpoint"]["module"], "Aggregate240SecondBracket", "Aggregate240CertifiedInterval"]
    module_names = part_modules + final_modules
    declared = {f"{CERTIFIED}.{name}.endpoint" for name in part_modules}
    declared |= {f"{CERTIFIED}.{name}" for name in [
        "aggregate_second_endpoint", "aggregate_second_terminal_prime", "aggregate_second_previous",
        "aggregate_second_bracket", "AggregateRows.rows_ok", "aggregate_first_endpoint"]}
    declared.add("OMA.S_mo_212985.BitSieve.aggregate_segment")
    declared |= {f"{RANGE}.AfterSecond.{name}" for name in [
        "second_skipped", "second_lower_pair", "no_new_lower_pair", "certified_through_prime_jump", "certified_interval"]}
    declared |= {f"{RANGE}.AfterFirst.{name}" for name in ["certified_interval", "following", "strict_prime_gap"]}

    checks = {}
    for name, raw in re.findall(r"^'([^']+)' depends on axioms:\s*\[([^\]]*)\]", logs, re.M):
        axioms = [x.strip() for x in raw.split(",")]
        extra = set(axioms) - ALLOWED_AXIOMS
        if extra:
            raise RuntimeError(f"unapproved axioms for {name}: {extra}")
        checks[name] = axioms
    if missing := declared - checks.keys():
        raise RuntimeError(f"missing axiom checks: {sorted(missing)}")

    times = {}
    for name, seconds, exit_code in re.findall(r"^(\w+) finished in ([\d.,]+) seconds \(exit (\d+)\)$", logs, re.M):
        if exit_code != "0":
            raise RuntimeError(f"compilation failed for {name}")
        times[name] = float(seconds.replace(",", "."))
    if missing := set(module_names) - times.keys():
        raise RuntimeError(f"missing compile times: {sorted(missing)}")
    wall = re.search(r"^Aggregate parts finished in ([\d.,]+) wall seconds with (\d+) workers$", logs, re.M)
    if wall is None or wall[2] != "3":
        raise RuntimeError("expected a completed three-worker parts build")

    dependencies = [
        "SomaDaMascaraPrima", "TabelaParaSomasAgregadas",
        "aggregate234_first_endpoint/Aggregate234FirstEndpoint", "lean-after-first/CertificadoDepoisDoEncontro",
        "lean-after-first/ContinuarDepoisDoEncontro",
    ]
    tool_paths = ["aggregate234_generate.py", "aggregate234_manifest.py", "aggregate240_manifest.py",
                  "aggregate240_compile.ps1", "aggregate240_build_record.py"]
    result = {
        "lean": subprocess.check_output([str(lean), "--version"], text=True).strip(),
        "mathlib_revision": subprocess.check_output(["git", "-C", str(mathlib), "rev-parse", "HEAD"], text=True).strip(),
        "parallel_workers": int(wall[2]),
        "lean_threads_per_worker": 1,
        "parts_wall_seconds": float(wall[1].replace(",", ".")),
        "manifest": digest(manifest_path),
        "tools": [digest(paths_root / name) for name in tool_paths],
        "dependencies": [digest(paths_root / (name + ext)) for name in dependencies for ext in (".lean", ".olean")],
        "built_modules": [
            {"module": name, "seconds": times[name], "exit_code": 0,
             "source": digest(directory / (name + ".lean")), "object": digest(directory / (name + ".olean"))}
            for name in module_names
        ],
        "logs": [digest(directory / name) for name in ("parts_build.log", "final_build.log")],
        "axiom_checks": dict(sorted(checks.items())),
    }
    (directory / "build_record.json").write_bytes((json.dumps(result, indent=2) + "\n").encode("utf-8"))
    print(f"Verified {len(declared)} axiom checks for {len(module_names)} built modules")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--lean", type=Path, default=Path(__file__).parent / "lean-4.33.1-windows/bin/lean.exe")
    parser.add_argument("--mathlib", type=Path, default=Path(__file__).parent / "mathlib")
    args = parser.parse_args()
    record(args.directory.resolve(strict=True), args.lean.resolve(strict=True), args.mathlib.resolve(strict=True))
