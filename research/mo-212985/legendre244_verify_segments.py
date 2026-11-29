"""Audit the segment chain, source digests, Lean exits and imported axioms."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re


CERTIFIED = "OMA.S_mo_212985.BitSieve.Certified"
AFTER_THIRD = "OMA.S_mo_212985.LowerFactors.Range.AfterThird"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def audit(plan):
    manifest_path = plan / "manifest.json"
    manifest = json.loads(manifest_path.read_bytes())
    parts = manifest["independent_parts"]
    anchors = {a["index"]: a["lmo"] for a in manifest["anchors"]}
    if any(a["lmo"] != a["deleglise_rivat"] for a in manifest["anchors"]):
        raise RuntimeError("anchor algorithms disagree")
    current = manifest["start"]
    for part in parts:
        if (part["start"] != current or part["initial"] != anchors[current]
                or part["result"] != anchors[part["end"]]):
            raise RuntimeError(f"broken chain at {part['module']}")
        current = part["end"]
    if current != manifest["end"] or sum(p["blocks"] for p in parts) != manifest["blocks"]:
        raise RuntimeError("inconsistent endpoint or block count")

    group = [manifest["sieve_rows"], *parts, manifest["linked_endpoint"], manifest["bracket"]]
    gap = "Legendre244ThirdCertifiedInterval"
    log_paths = [plan / "build.log", plan / "gap.log"]
    logs = "\n".join(path.read_text(encoding="utf-8-sig") for path in log_paths)
    timing = {}
    for module, seconds, code in re.findall(r"^(\w+) ([\d.,]+) seconds exit (\d+)$", logs, re.M):
        if code != "0":
            raise RuntimeError(f"Lean failed for {module}")
        timing[module] = float(seconds.replace(",", "."))
    wall = re.search(r"^Total ([\d.,]+) wall seconds$", logs, re.M)
    if wall is None:
        raise RuntimeError("missing wall time")

    axioms = {}
    for name, raw in re.findall(r"^'([^']+)' depends on axioms:\s*\[([^\]]*)\]", logs, re.M):
        used = [item.strip() for item in raw.split(",")]
        if set(used) - AXIOMS:
            raise RuntimeError(f"unapproved axioms for {name}: {used}")
        axioms[name] = used
    required = {f"{CERTIFIED}.{part['module']}.endpoint" for part in parts}
    required |= {f"{CERTIFIED}.{name}" for name in (
        "Legendre244Rows.rows_ok", "aggregate_third_endpoint", "aggregate_third_terminal_prime",
        "aggregate_third_previous", "aggregate_third_bracket", "aggregate_second_endpoint")}
    required.add("OMA.S_mo_212985.BitSieve.aggregate_segment")
    required |= {f"{AFTER_THIRD}.{name}" for name in (
        "through_jump", "third_skipped", "third_lower_pair", "certified_through_prime_jump")}
    if missing := required - axioms.keys():
        raise RuntimeError(f"missing axiom checks: {sorted(missing)}")

    modules = []
    for part in [*group, {"module": gap, "source": gap + ".lean"}]:
        module = part["module"]
        source = plan / part["source"]
        source_hash = digest(source)
        if "sha256" in part and source_hash != part["sha256"]:
            raise RuntimeError(f"source SHA-256 mismatch for {module}")
        if re.search(r"\b(sorry|admit|axiom|native_decide)\b", source.read_text(encoding="utf-8")):
            raise RuntimeError(f"unexpected proof placeholder or axiom in {module}")
        modules.append({"module": module, "source_sha256": source_hash,
                        "object_sha256": digest(plan / (module + ".olean")),
                        "seconds": timing[module], "exit_code": 0})

    result = {"manifest_sha256": digest(manifest_path), "modules": modules,
              "prime_certificate_wall_seconds": float(wall[1].replace(",", ".")),
              "log_sha256": {path.name: digest(path) for path in log_paths},
              "axiom_checks": dict(sorted(axioms.items()))}
    (plan / "build_record.json").write_bytes((json.dumps(result, indent=2) + "\n").encode("utf-8"))
    print(f"Verified {len(modules)} compiled modules and {len(required)} axiom checks")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    args = parser.parse_args()
    audit(args.directory)
