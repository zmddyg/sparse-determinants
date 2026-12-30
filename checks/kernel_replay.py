"""Export the named statements with dependencies and replay them sequentially.

Run under 'lake env python -B checks/kernel_replay.py' after 'lake build'.
Uses only Python's standard library and Lean 4.37.1's bundled executables.
This is a local audit for sources you trust. It is not a sandbox.
"""
import argparse
import hashlib
import json
import os
from datetime import datetime, timezone
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
NAMES = [
    "all_densities", "total_budget", "mean_density", "equality_iff_designs",
    "budget_equality_iff", "stability", "inverse_denominator", "field_sharp", "exact_614",
]
TARGETS = ["SparseDet." + x for x in NAMES]
PERMITTED = ["propext", "Classical.choice", "Quot.sound"]
KERNELS = {
    "lean": ["leanchecker", "--from-export"],
    "paranoid": ["leanchecker-paranoid", "--from-export"],
    "nanoda": ["nanoda_bin"],
    "con-ron": ["con-ron", "--jobs=1"],
    "con-leche": ["con-leche", "--jobs=1"],
    "lean4lean": ["lean4lean", "--import"],
}


def digest(source):
    with open(source, "rb") as fp:
        h = hashlib.sha256()
        for block in iter(lambda: fp.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()


def call(cmd, **kwargs):
    exe = shutil.which(cmd[0])
    if not exe:
        raise RuntimeError(f"{cmd[0]} not found. Run from a Lean 4.37.1 Lake environment.")
    start = time.monotonic()
    proc = subprocess.run([exe, *cmd[1:]], cwd=ROOT, **kwargs)
    duration = time.monotonic() - start
    if proc.returncode:
        raise RuntimeError(f"{cmd[0]} returned {proc.returncode}")
    return duration


def show_report(report, path):
    if path:
        path = path.resolve()
        if path.suffix != ".json" or path.name in ("lake-manifest.json", "lakefile.json"):
            raise ValueError("Choose a separate .json output for the replay report.")
        path.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile("w", dir=path.parent, encoding="utf-8",
                                         delete=False, newline="\n") as fp:
            json.dump(report, fp, indent=2)
            fp.write("\n")
        os.replace(fp.name, path)


def sources():
    files = [ROOT / p for p in ("lean-toolchain", "lakefile.toml", "lake-manifest.json",
                                "SparseDet.lean", "Audit.lean", "checks/statements.txt",
                                "checks/kernel_replay.py")]
    files += sorted((ROOT / "SparseDet").glob("*.lean"))
    return {p.relative_to(ROOT).as_posix(): digest(p) for p in files}


def check_export(path):
    """Check the root names, proof fields and axiom declarations in the actual export."""
    names, axioms, proved = {0: ""}, [], set()
    with path.open("rb") as fp:
        for line in fp:
            if b'"in":' not in line and b'"axiom":' not in line and b'"thm":' not in line:
                continue
            entry = json.loads(line)
            if "in" in entry:
                arg = entry["str"] if "str" in entry else entry["num"]
                prefix = names[arg["pre"]]
                part = arg["str"] if "str" in arg else str(arg["i"])
                names[entry["in"]] = prefix + "." + part if prefix else part
            if "axiom" in entry:
                axioms.append(names[entry["axiom"]["name"]])
            if "thm" in entry:
                item = entry["thm"]
                name = names[item["name"]]
                if name in TARGETS and "type" in item and "value" in item:
                    proved.add(name)
    if sorted(axioms) != sorted(PERMITTED) or proved != set(TARGETS):
        raise RuntimeError(f"Unexpected axiom set or missing proof terms: {axioms}, {proved}")
    return sorted(axioms)



def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all", action="store_true", help="use all six bundled replay programs")
    parser.add_argument("--only", nargs="+", choices=list(KERNELS))
    parser.add_argument("--report", type=Path, help="write a machine-readable local record")
    args = parser.parse_args()
    os.environ["LEAN_NUM_THREADS"] = "1"
    os.environ["LEAN_ABORT_ON_PANIC"] = "1"
    checks = list(KERNELS) if args.all else args.only or ["lean"]
    report = {"status": "incomplete", "utc": datetime.now(timezone.utc).isoformat(),
              "roots": TARGETS, "permitted": PERMITTED, "expected_checks": checks, "checks": {}}
    show_report(report, args.report)
    report["version"] = subprocess.check_output(["lean", "--version"], cwd=ROOT, text=True).strip()
    report["sources"] = sources()
    call(["lake", "--no-build", "build", "SparseDet"])
    show_report(report, args.report)
    with tempfile.TemporaryDirectory(prefix="sparse-det-") as td:
        folder = Path(td)
        audit = folder / "audit.txt"
        with audit.open("wb") as out:
            call(["lean", "-j1", "-DwarningAsError=true", "Audit.lean"], stdout=out)
        actual = audit.read_text(encoding="utf-8").strip()
        expected = (ROOT / "checks" / "statements.txt").read_text(encoding="utf-8").strip()
        if actual != expected:
            raise RuntimeError("Audit output differs from the reviewed declarations in checks/statements.txt.")
        lines = actual.splitlines()
        report["observed"] = {}
        for target in TARGETS:
            prefix = "'" + target + "' depends on axioms: "
            matched = [line[len(prefix):] for line in lines if line.startswith(prefix)]
            if len(matched) != 1 or set(matched[0].strip("[]").split(", ")) != set(PERMITTED):
                raise RuntimeError(f"Axiom audit failed on {target}: {matched!r}")
            report["observed"][target] = matched[0].strip("[]").split(", ")
        print("Axiom audit passed for all", len(TARGETS), "declarations.", flush=True)
        export = folder / "proof.ndjson"
        with export.open("wb") as out:
            call(["leanexport", "SparseDet", "--", *TARGETS], stdout=out)
        report.update(export_bytes=export.stat().st_size, export_sha256=digest(export))
        report["export_axioms"] = check_export(export)
        show_report(report, args.report)
        print("Export", report["export_bytes"], "bytes", report["export_sha256"], flush=True)
        config = folder / "nanoda.json"
        config.write_text(json.dumps({
            "use_stdin": False, "export_file_path": str(export),
            "permitted_axioms": PERMITTED, "unpermitted_axiom_hard_error": True,
            "num_threads": 1, "nat_extension": True, "string_extension": True,
        }), encoding="utf8")
        for key in checks:
            print("Replaying", key, flush=True)
            try:
                duration = call([*KERNELS[key], str(config if key == "nanoda" else export)])
                report["checks"][key] = "accepted"
                print(f"{key} accepted ({duration:.1f}s)", flush=True)
            except (RuntimeError, OSError) as e:
                report["checks"][key] = str(e)
                print(str(e), file=sys.stderr, flush=True)
            show_report(report, args.report)
        if report["sources"] != sources() or not all(report["checks"].get(k) == "accepted" for k in checks):
            report["status"] = "failed"
            show_report(report, args.report)
            raise SystemExit(1)
        report["status"] = "accepted"
        show_report(report, args.report)
        print("All requested replays passed.", flush=True)


if __name__ == "__main__":
    main()
