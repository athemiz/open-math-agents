"""Build and audit the kernel-certified extension of the sixth window."""

from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
from time import perf_counter


HERE = Path(__file__).resolve().parent
WORK = HERE.parents[1]
DEPENDENCIES = (
    "sixth-boundary", "lower-sixth-range", "lower-block-kernel", "local-prime-masses",
    "lower-sixth-endpoint", "upper-sixth", "fifth-boundary", "lower-fifth", "upper-fifth",
    "fourth-boundary", "fourth-fast-oracle", "lower-fourth", "lean-after-fourth",
    "lean-after-third", "lean-after-second", "lean-after-first", "lean-lower-factors",
    "lean-ate-2a26", "legendre244_third_endpoint", "aggregate234_first_endpoint",
    "aggregate240_second_endpoint",
)
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def compile_one(module, expected_hash, lean, env, version, resume):
    source = HERE / f"{module}.lean"
    output = HERE / f"{module}.olean"
    log = HERE / f"{module}.log"
    stamp = HERE / f"{module}.build.json"
    source_hash = digest(source)
    if source_hash != expected_hash:
        raise ValueError(f"Source checksum mismatch: {source}")
    if resume and stamp.is_file() and output.is_file() and log.is_file():
        record = json.loads(stamp.read_bytes())
        if (record["source_sha256"] == source_hash and record["olean_sha256"] == digest(output)
                and record["lean_version"] == version):
            return record

    began = perf_counter()
    with log.open("wb") as stream:
        cmd = [str(lean), "-j", "1", f"--root={HERE}", "-o", str(output), str(source)]
        with subprocess.Popen(cmd, stdout=stream, stderr=subprocess.STDOUT, env=env,
                              creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0)) as process:
            print(f"{module} PID {process.pid}", flush=True)
            status = process.wait()
    elapsed = round(perf_counter() - began, 3)
    print(f"{module} finished in {elapsed}s with exit code {status}", flush=True)
    if status != 0:
        raise RuntimeError(log.read_text(encoding="utf8"))
    record = {"module": module, "pid": process.pid, "elapsed_seconds": elapsed,
              "source_sha256": source_hash, "olean_sha256": digest(output), "lean_version": version}
    stamp.write_text(json.dumps(record, indent=2) + "\n", encoding="utf8")
    return record


def audit_log(module, names):
    path = HERE / f"{module}.log"
    report = path.read_text(encoding="utf8")
    summary = {}
    for name in names:
        match = re.search(rf"\.{name}' depends on axioms: \[([^\]]+)\]", report)
        axioms = [item.strip() for item in match[1].split(",")] if match else []
        if not match or not set(axioms) <= AXIOMS:
            raise ValueError(f"Unexpected axiom report for {name}: {axioms}")
        summary[name] = axioms
    print(report, end="")
    return summary


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=Path, default=WORK / "lean-4.33.1-windows/bin/lean.exe")
    parser.add_argument("--mathlib", type=Path, default=WORK / "mathlib")
    parser.add_argument("--workers", type=int, choices=(1, 2), default=2)
    parser.add_argument("--resume", action="store_true")
    parser.add_argument("--rounding-only", action="store_true")
    args = parser.parse_args()

    lean = args.lean.resolve(strict=True)
    mathlib = args.mathlib.resolve(strict=True)
    libraries = [mathlib / ".lake/build/lib/lean", *sorted(mathlib.glob(".lake/packages/*/.lake/build/lib/lean")),
                 HERE, *(WORK / name for name in DEPENDENCIES), WORK]
    if any(not path.is_dir() for path in libraries):
        raise FileNotFoundError("One of the existing Lean library directories is missing")
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, libraries)))
    version = subprocess.check_output([str(lean), "--version"], text=True).strip()
    if "4.33.1" not in version:
        raise ValueError(f"Expected Lean 4.33.1 for the existing objects, found {version}")

    manifest = json.loads((HERE / "manifest.json").read_bytes())
    if args.rounding_only:
        previous = json.loads((HERE / "build_record.json").read_bytes())
        rounding = json.loads((HERE / "rounding_manifest.json").read_bytes())
        if not previous["complete"] or previous["closed_value_bound"] != rounding["unrounded_bound"]:
            raise ValueError("The unrounded certificate has not been verified for this bound")
        module = rounding["module"]
        record = compile_one(module, rounding["source_sha256"], lean, env, version, args.resume)
        rounding_log = {"complete": True, "unrounded_bound": rounding["unrounded_bound"],
                        "closed_value_bound": rounding["rounded_bound"], "module": record,
                        "axioms": audit_log(module, ("next_triangle_interval", "certified_rounded_bound"))}
        (HERE / "rounding_build_record.json").write_text(json.dumps(rounding_log, indent=2) + "\n",
                                                          encoding="utf8")
        return
    hashes = manifest["other_source_hashes"] | {part["module"]: part["sha256"] for part in manifest["parts"]}

    def build(module):
        return compile_one(module, hashes[module], lean, env, version, args.resume)

    began = perf_counter()
    records = [build("BeyondSixthRows")]
    with ThreadPoolExecutor(max_workers=args.workers) as pool:
        records.extend(pool.map(build, (part["module"] for part in manifest["parts"])))
    records.append(build("BeyondSixthCoverage"))
    records.append(build("AuditBeyondSixthCoverage"))
    summary = {"complete": True, "workers": args.workers, "lean_version": version,
               "elapsed_seconds": round(perf_counter() - began, 3), "modules": records,
               "closed_value_bound": manifest["formal_bound"],
               "axioms": audit_log("AuditBeyondSixthCoverage", ("certified_exact_bound", "certified_milestone"))}
    (HERE / "build_record.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf8")


if __name__ == "__main__":
    main()
