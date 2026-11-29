"""Replay the fourth upper sources and audit their Lean build record."""

from argparse import ArgumentParser
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory


WORK = Path(__file__).resolve().parent
ROOT = WORK.parent
GENERATED = (
    "FourthCubeRows", "FourthFullRows", *(f"FourthSmallBand{i:03}" for i in range(1, 6)),
    "FourthSmallPrefix", *(f"FourthSemiprimePart{i}" for i in range(1, 5)),
    "FourthSemiprimeNumerics",
)
AUTHORED = (
    "FourthMeissel", "FourthPrefixTable", "FourthSemiprimeEval", "FourthComputeSemiprimes",
    "FourthPrimeGap", "FourthTinyPrefix", "FourthPrimeOracle",
)
SCRIPTS = (
    "fourth_prepare_basis.py", "fourth_prepare_small.py", "fourth_prepare_semiprimes.py",
    "make_aggregate_rows.py", "aggregate234_generate.py", "aggregate234_manifest.py",
    "fourth_lean.ps1", "fourth_upper_audit.py",
)
SUPPORT = (
    "work/TabelaParaSomasAgregadas.lean", "work/SomaCrivoLegendre.lean",
    "work/SomaDaMascaraPrima.lean", "work/CrivoExecutavelDosQuocientes.lean",
    "work/legendre244_correct.lean", "work/legendre244_eval.lean", "work/legendre244_anchors.lean",
    "work/lean-after-first/ContinuarDepoisDoEncontro.lean", "outputs/CrivoPorBits.lean",
    "outputs/SegmentosDaMascara.lean", "outputs/PotenciasPrimasNaJanela.lean",
)
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
EXPECTED_PREFIXES = {1343338848: 44000969985220857, 1343338849: 44000971328559706}


def digest(path):
    data = path.read_bytes()
    name = path.relative_to(ROOT) if path.is_relative_to(ROOT) else path
    return {"path": name.as_posix(), "sha256": sha256(data).hexdigest(), "bytes": len(data)}


def replay(plan):
    with TemporaryDirectory(prefix="fourth-upper-replay-", dir=WORK) as scratch:
        target = Path(scratch)
        for script, options in (
            ("fourth_prepare_basis.py", ["--cube"]), ("fourth_prepare_basis.py", ["--full"]),
            ("fourth_prepare_small.py", []), ("fourth_prepare_semiprimes.py", []),
        ):
            subprocess.run([sys.executable, WORK / script, target, *options], check=True)
        for name in [*(f"{m}.lean" for m in GENERATED), "small_manifest.json"]:
            if (target / name).read_bytes() != (plan / name).read_bytes():
                raise ValueError(f"regenerated source differs: {name}")


def audit_module(plan, module):
    source, olean, log = (plan / f"{module}.{ext}" for ext in ("lean", "olean", "log"))
    if re.search(r"\b(?:sorry|admit|native_decide)\b", source.read_text(encoding="utf-8-sig")):
        raise ValueError(f"unexpected proof construct: {source}")
    output = log.read_text(encoding="utf-8-sig")
    timing = re.search(rf"^{module} ([0-9.,]+) seconds exit 0\s*$", output, re.M)
    if not timing or "error:" in output or olean.stat().st_mtime < source.stat().st_mtime:
        raise ValueError(f"invalid or stale build for {module}")
    audits = {}
    for theorem, axioms in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", output):
        names = [name.strip() for name in axioms.split(",") if name.strip()]
        if set(names) - ALLOWED_AXIOMS:
            raise ValueError(f"unexpected axioms for {theorem}: {names}")
        audits[theorem] = names
    for theorem in re.findall(r"'([^']+)' does not depend on any axioms", output):
        audits[theorem] = []
    if not audits:
        raise ValueError(f"missing axiom audit for {module}")
    return {"module": module, "source": digest(source), "object": digest(olean),
            "seconds": float(timing[1].replace(",", ".")), "audit": audits}


def independent_checks(primesum):
    records = []
    if primesum is None:
        return records
    for cutoff, expect in EXPECTED_PREFIXES.items():
        result = {"cut": cutoff}
        for algorithm in ("deleglise_rivat", "lmo"):
            output = subprocess.check_output(
                [primesum, str(cutoff), "--" + algorithm, "--threads=1"], text=True
            )
            value = int(output.strip().splitlines()[0])
            if value != expect:
                raise ValueError(f"{algorithm}({cutoff}) gave {value}, expected {expect}")
            result[algorithm] = value
        records.append(result)
    return records


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--plan", type=Path, default=WORK / "lean-after-fourth")
    parser.add_argument("--mathlib", type=Path, default=WORK / "mathlib")
    parser.add_argument("--primesum", type=Path, help="Run optional independent DR and LMO checks.")
    parser.add_argument("--out", type=Path, default=WORK / "fourth_upper_manifest.json")
    args = parser.parse_args()
    plan = args.plan.resolve()
    replay(plan)
    modules = [audit_module(plan, module) for module in (*GENERATED, *AUTHORED)]
    manifest = {
        "lean_toolchain": (args.mathlib / "lean-toolchain").read_text().strip(),
        "mathlib_rev": subprocess.check_output(
            ["git", "-C", str(args.mathlib), "rev-parse", "HEAD"], text=True
        ).strip(),
        "cut": 1343338849,
        "radius": 1103,
        "prime_lookup_cap": 1216847,
        "fourth_triangle": 44000970048906445,
        "semiprime_correction": 28397779524081127,
        "independent_checks": independent_checks(args.primesum.resolve() if args.primesum else None),
        "generated_sources_replayed_byte_for_byte": len(GENERATED),
        "input_sources": [digest(path) for path in (
            *(WORK / name for name in SCRIPTS), *(ROOT / name for name in SUPPORT),
            (args.mathlib / "OMAStatements/S_mo_212985.lean").resolve(),
        )],
        "small_manifest": digest(plan / "small_manifest.json"),
        "modules": modules,
    }
    args.out.write_bytes((json.dumps(manifest, indent=2) + "\n").encode())
    print(f"Audited {len(modules)} Lean modules. Replayed {len(GENERATED)} generated sources.")
    print(f"SHA-256 {digest(args.out.resolve())['sha256']}  {args.out}")


if __name__ == "__main__":
    main()
