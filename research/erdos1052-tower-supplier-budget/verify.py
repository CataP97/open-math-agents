"""Replay the Lean proofs and independent arithmetic for the layer bound."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def run(*command, cwd=None):
    child = subprocess.run(command, cwd=cwd, capture_output=True, text=True)
    if child.returncode:
        sys.stderr.write(child.stdout + child.stderr)
        child.check_returncode()
    return child.stdout


def compile_module(fc, work, module, warnings):
    return run(
        "lake", "env", "sh", "-c",
        'export LEAN_PATH="$1:$LEAN_PATH"; shift; exec lean -j 1 "$@"',
        "verify", str(work), f"-DwarningAsError={'true' if warnings else 'false'}",
        f"--root={work}", "-o", str(work / f"{module}.olean"),
        str(work / f"{module}.lean"), cwd=fc,
    )


def main():
    reader = argparse.ArgumentParser(description=__doc__)
    reader.add_argument("--fc", type=Path, required=True)
    reader.add_argument("--oma", type=Path, required=True)
    args = reader.parse_args()
    fc, oma = args.fc.resolve(), args.oma.resolve()
    manifest = json.loads((ROOT / "verification.json").read_text())
    assert run("git", "rev-parse", "HEAD", cwd=fc).strip() == manifest["formal_conjectures"]
    assert run("git", "rev-parse", "HEAD", cwd=fc / ".lake/packages/mathlib").strip() == manifest["mathlib"]
    assert f"version {manifest['lean']}" in run("lake", "env", "lean", "--version", cwd=fc)
    for name, expected in manifest["sources"].items():
        assert sha256((ROOT / name).read_bytes()).hexdigest() == expected, name
    with tempfile.TemporaryDirectory(prefix="erdos1052-layer-replay-") as directory:
        work = Path(directory)
        for ancestor in manifest["merged_ancestors"]:
            path = ancestor["path"]
            dest = work / (ancestor["module"] + ".lean")
            dest.parent.mkdir(exist_ok=True)
            data = subprocess.check_output(["git", "show", f"{manifest['oma']}:{path}"], cwd=oma)
            assert sha256(data).hexdigest() == ancestor["sha256"], path
            dest.write_bytes(data)
            compile_module(fc, work, ancestor["module"], warnings=False)
        audit = ""
        for module in ("TowerSupport", "UnitaryBudget"):
            shutil.copyfile(ROOT / (module + ".lean"), work / (module + ".lean"))
            audit += compile_module(fc, work, module, warnings=True)
    found = re.findall(r"'(Erdos1052TowerSupport\.\w+)' depends on axioms: \[([^\]]+)\]", audit)
    axioms = {name: sorted(value.strip() for value in values.split(",")) for name, values in found}
    assert axioms == manifest["theorems"]
    assert all(set(values) <= ALLOWED for values in axioms.values())
    arithmetic = json.loads(run(sys.executable, str(ROOT / "replay.py")))
    assert arithmetic == manifest["arithmetic"]
    print(json.dumps({"theorems": axioms, "arithmetic": arithmetic}, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
