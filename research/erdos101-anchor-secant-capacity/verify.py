"""Replay the anchor capacity theorems and integer checks."""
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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fc", type=Path, required=True)
    fc = parser.parse_args().fc.resolve()
    manifest = json.loads((ROOT / "verification.json").read_text())
    assert run("git", "rev-parse", "HEAD", cwd=fc).strip() == manifest["formal_conjectures"]
    assert run("git", "rev-parse", "HEAD", cwd=fc / ".lake/packages/mathlib").strip() == manifest["mathlib"]
    assert f"version {manifest['lean']}" in run("lake", "env", "lean", "--version", cwd=fc)
    for name, expected in manifest["sources"].items():
        assert sha256((ROOT / name).read_bytes()).hexdigest() == expected, name
    audit = ""
    with tempfile.TemporaryDirectory(prefix="erdos101-anchor-capacity-") as temp:
        work = Path(temp)
        for name in ("IncidencePairs", "AnchorCapacity", "DenseTriples"):
            shutil.copyfile(ROOT / (name + ".lean"), work / (name + ".lean"))
            audit += run(
                "lake", "env", "sh", "-c",
                'export LEAN_PATH="$1:$LEAN_PATH"; exec lean -j 1 -DwarningAsError=true '
                '--root="$1" -o "$1/$2.olean" "$1/$2.lean"',
                "verify", str(work), name, cwd=fc,
            )
    found = re.findall(r"'(Erdos101AnchorCapacity\.\w+)' depends on axioms: \[([^\]]+)\]", audit)
    theorems = {name: sorted(a.strip() for a in values.split(",")) for name, values in found}
    assert theorems == manifest["theorems"]
    assert all(set(axioms) <= ALLOWED for axioms in theorems.values())
    arithmetic = json.loads(run(sys.executable, str(ROOT / "replay.py")))
    assert arithmetic == manifest["arithmetic"]
    print(json.dumps({"theorems": theorems, "arithmetic": arithmetic}, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
