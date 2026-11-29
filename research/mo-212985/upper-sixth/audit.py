"""Audit the Lean build, arithmetic controls, and artifact hashes for the sixth bracket."""

from hashlib import sha256
import json
from math import isqrt, prod
from pathlib import Path
import re
from collections import Counter

HERE = Path(__file__).resolve().parent
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
NAMESPACE = "OMA.S_mo_212985.LowerFactors.Range.AfterSixth"
FINAL = {f"{NAMESPACE}.{name}" for name in ("terminal_prime", "sixth_prime_sum", "sixth_bracket", "sixth_crossing",
                                           "sixth_excess", "sixth_skipped")}


def sha(path):
    return sha256(path.read_bytes()).hexdigest()


def main():
    manifest = json.loads((HERE / "manifest.json").read_text(encoding="utf-8"))
    build = json.loads((HERE / "build_record.json").read_text(encoding="utf-8-sig"))
    assert build["workers"] == 1 and "version 4.33.1" in build["lean_version"]
    assert set(build["modules"]) == set(manifest["modules"])
    modules = {}
    for module in manifest["modules"]:
        lean = HERE / (module + ".lean")
        binary = HERE / (module + ".olean")
        log = HERE / (module + ".log")
        record = build["modules"][module]
        assert sha(lean) == record["source_sha256"] and sha(binary) == record["object_sha256"]
        assert not re.search(r"\b(?:sorry|admit|native_decide)\b", lean.read_text(encoding="utf-8"))
        diagnostics = log.read_text(encoding="utf-8-sig")
        assert not re.search(r"^(?:.*:\d+:\d+: )?error:", diagnostics, flags=re.M)
        warnings = Counter(re.findall(r"^.*:\d+:\d+: warning: (.+)$", diagnostics, flags=re.M))
        if module == "SixthRoughNumeric":
            assert set(warnings) <= {"try 'simp' instead of 'simpa'", "this tactic is never executed",
                                     "Unused tactic linter: `decide` does nothing"}
        else:
            assert not warnings
        assert warnings == Counter({line["text"]: line["count"] for line in record.get("warnings", [])})
        checked = dict((name, re.split(r",\s*", found)) for name, found in
                       re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]", diagnostics))
        assert checked == record["checked_axioms"] and checked
        assert all(set(ax) <= AXIOMS for ax in checked.values())
        modules[module] = {"log_sha256": sha(log), "checked_axioms": checked, "warnings": warnings}
    assert set(modules["SixthUpper"]["checked_axioms"]) == FINAL
    for relative, wanted in build["dependencies"].items():
        assert sha(HERE.parent / relative) == wanted

    n = manifest["cutoff"]
    t = manifest["triangular_index"]
    y = manifest["triangular_candidate"]
    p_sum = manifest["prime_sum"]
    before = manifest["preceding_prime_sum"]
    assert all(n % d for d in range(2, isqrt(n) + 1))
    assert prod([2, 2, 3, 7, 11, 3229267]) == n - 1 and pow(6, n - 1, n) == 1
    assert all(pow(6, (n - 1) // q, n) != 1 for q in (2, 3, 7, 11, 3229267))
    assert y == t * (t + 1) // 2 and before < y < p_sum
    assert p_sum == manifest["sifted"] - manifest["semiprime_correction"]
    assert p_sum - before == n and p_sum - y == manifest["excess"]
    for endpoint, value in ((n - 1, before), (n, p_sum)):
        assert all(x == value for x in manifest["primesum_controls"].get(str(endpoint), {}).values())

    extra_inputs = ["upper-sixth/generate.py", "upper-sixth/build.ps1", "upper-sixth/audit.py",
                    "upper-sixth/manifest.json", "upper-sixth/build_record.json", "aggregate234_generate.py",
                    "aggregate234_manifest.py", "fourth_prepare_basis.py", "make_aggregate_rows.py",
                    "fourth-fast-oracle/FastRoughWheel.lean", "fourth-fast-oracle/FastFourthKernel.lean",
                    "lean-after-fourth/FourthSmallBand001.lean", "lean-after-fourth/FourthCubeRows.lean"]
    hashes = {name: sha(HERE.parent / name) for name in extra_inputs}
    audit = dict(modules=modules, inputs_sha256=hashes, independently_rechecked_terminal_prime=n,
                 lower_distance=y-before, excess=p_sum-y, no_axioms_beyond=sorted(AXIOMS))
    (HERE / "audit_record.json").write_text(json.dumps(audit, indent=2) + "\n", encoding="utf-8")
    print(f"Verified {len(modules)} modules. P({n-1})={before}; P({n})={p_sum}; E={p_sum-y}.")


if __name__ == "__main__":
    main()
