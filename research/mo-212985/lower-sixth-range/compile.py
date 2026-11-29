"""Compile the lower cutoff interval between the fifth and sixth pairs and verify its kernel axiom reports."""

from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
from time import perf_counter


ROOT = Path(__file__).resolve().parent
WORK = ROOT.parent
SUPPORT = "SixthLowerRangeAnchor"
AUDIT = "AuditSixthLowerRange"
OLDER_LIBS = (
    "lower-fifth", "lower-fourth", "lean-after-third", "legendre244_third_endpoint",
    "lean-after-second", "aggregate240_second_endpoint", "lean-after-first",
    "aggregate234_first_endpoint", "lean-lower-factors", "lean-ate-2a26",
)
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def lean_environment(mathlib, extra_paths):
    libraries = [mathlib / ".lake/build/lib/lean"]
    libraries.extend(sorted(mathlib.glob(".lake/packages/*/.lake/build/lib/lean")))
    libraries.extend([ROOT, WORK, *(WORK / name for name in OLDER_LIBS), *extra_paths])
    absent = [str(path) for path in libraries if not path.is_dir()]
    if absent:
        raise FileNotFoundError("Missing library directories: " + ", ".join(absent))
    return dict(os.environ, LEAN_PATH=os.pathsep.join(str(path) for path in libraries))


def check_axioms():
    report = (ROOT / f"{AUDIT}.log").read_text(encoding="utf8")
    result = {}
    for theorem in ("clear_before_sixth", "fifth_lower_at_start"):
        match = re.search(re.escape(theorem) + r"' depends on axioms: \[([^\]]+)\]", report)
        if not match:
            raise ValueError(f"Missing audit result for {theorem}")
        axioms = [name.strip() for name in match[1].split(",")]
        if set(axioms) != AXIOMS:
            raise ValueError(f"Unexpected axioms for {theorem}: {axioms}")
        result[theorem] = axioms
    return result


def main():
    cli = ArgumentParser(description=__doc__)
    default_lean = WORK / "lean-4.33.1-windows/bin/lean.exe"
    cli.add_argument("--lean", type=Path, default=default_lean)
    cli.add_argument("--mathlib", type=Path, default=WORK / "mathlib")
    cli.add_argument("--library", type=Path, action="append", default=[])
    cli.add_argument("--workers", type=int, choices=range(1, 4), default=3)
    cli.add_argument("--resume", action="store_true")
    cli.add_argument("--modules", nargs="+", help="compile only these named modules")
    args = cli.parse_args()
    lean = args.lean.resolve(strict=True)
    env = lean_environment(args.mathlib.resolve(), [path.resolve() for path in args.library])
    version = subprocess.check_output([str(lean), "--version"], env=env, text=True).strip()
    if "4.33.1" not in version:
        raise ValueError(f"Expected Lean 4.33.1, read {version}")
    flags = getattr(subprocess, "CREATE_NO_WINDOW", 0)

    def compile_one(item):
        module, expected = item
        source = ROOT / f"{module}.lean"
        obj = ROOT / f"{module}.olean"
        log = ROOT / f"{module}.log"
        stamp = ROOT / f"{module}.build.json"
        source_hash = digest(source)
        if expected is not None and source_hash != expected:
            raise ValueError(f"Source hash mismatch: {source}")
        if args.resume and stamp.is_file() and obj.is_file() and log.is_file():
            try:
                record = json.loads(stamp.read_bytes())
            except (json.JSONDecodeError, UnicodeDecodeError):
                record = None
            if (isinstance(record, dict) and record.get("source_sha256") == source_hash
                    and record.get("olean_sha256") == digest(obj) and record.get("lean_version") == version):
                return record
        print(f"Starting {module}", flush=True)
        for attempt in (1, 2):
            began = perf_counter()
            attempt_log = log if attempt == 1 else ROOT / f"{module}.retry.log"
            with attempt_log.open("wb") as output:
                run = subprocess.run(
                    [str(lean), "-j", "1", f"--root={ROOT}", "-o", str(obj), str(source)],
                    stdout=output, stderr=subprocess.STDOUT, env=env,
                    creationflags=flags, check=False,
                )
            elapsed = perf_counter() - began
            print(f"{module} attempt={attempt} elapsed={elapsed:.3f}s exit={run.returncode}", flush=True)
            if run.returncode == 0:
                if attempt == 2:
                    log.write_bytes(attempt_log.read_bytes())
                record = {
                    "module": module, "source_sha256": source_hash,
                    "olean_sha256": digest(obj), "lean_version": version,
                    "elapsed_seconds": round(elapsed, 3), "attempt": attempt,
                }
                temporary = stamp.with_suffix(".tmp")
                temporary.write_text(json.dumps(record, indent=2) + "\n", encoding="utf8")
                temporary.replace(stamp)
                return record
        raise RuntimeError(f"Compile failed: {module}. See {log} and {attempt_log}.")

    if args.modules:
        manifest_path = ROOT / "manifest.json"
        hashes = {}
        if manifest_path.is_file():
            manifest = json.loads(manifest_path.read_bytes())
            hashes = {part["module"]: part["sha256"] for part in manifest["parts"]}
            hashes[manifest["rows_module"]] = manifest["rows_sha256"]
            hashes[manifest["final_module"]] = manifest["final_sha256"]
        for module in args.modules:
            compile_one((module, hashes.get(module)))
        return

    began = perf_counter()
    manifest_path = ROOT / "manifest.json"
    manifest = json.loads(manifest_path.read_bytes())
    parts = [(part["module"], part["sha256"]) for part in manifest["parts"]]
    with ThreadPoolExecutor(max_workers=args.workers) as pool:
        records = list(pool.map(compile_one, [
            (manifest["rows_module"], manifest["rows_sha256"]), (SUPPORT, None)
        ]))
        records.extend(pool.map(compile_one, parts))
    records.append(compile_one((manifest["final_module"], manifest["final_sha256"])))
    records.append(compile_one((AUDIT, None)))
    build = {
        "complete": True, "manifest_sha256": digest(manifest_path), "lean_version": version,
        "workers": args.workers, "elapsed_seconds": round(perf_counter() - began, 3),
        "sum_module_seconds": round(sum(item["elapsed_seconds"] for item in records), 3),
        "axioms": check_axioms(), "modules": records,
    }
    (ROOT / "build_record.json").write_text(json.dumps(build, indent=2) + "\n", encoding="utf8")
    print(f"Verified {len(records)} modules and the final reimport.", flush=True)


if __name__ == "__main__":
    main()
