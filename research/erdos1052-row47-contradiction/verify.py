"""Rebuild the proof modules and check the independent finite replay."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
MODULES = ('ExactAudit', 'ReservedTernary', 'PathPotential', 'PathAdmissible', 'PathProfileData', 'IntegerPath', 'CompleteProfiles', 'Row47Implication', 'Row47Solution')
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
AUDIT = re.compile(r"'([^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)")


def run(command, directory=None):
    result = subprocess.run(command, cwd=directory, capture_output=True, text=True, env=os.environ)
    if result.returncode:
        sys.stderr.write(result.stdout + result.stderr)
        result.check_returncode()
    return result.stdout


def inspect(text):
    return {name: sorted(a.strip() for a in values.split(",") if a.strip())
            for name, values in AUDIT.findall(text)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fc", type=Path, required=True)
    parser.add_argument("--modules-src", type=Path, required=True)
    parser.add_argument("--modules-olean", type=Path, required=True)
    args = parser.parse_args()
    fc = args.fc.resolve()
    src = args.modules_src.resolve()
    build = args.modules_olean.resolve()
    manifest = json.loads((ROOT / "verification.json").read_text())
    assert run(["git", "rev-parse", "HEAD"], fc).strip() == manifest["formal_conjectures"]
    assert run(["git", "rev-parse", "HEAD"], fc / ".lake/packages/mathlib").strip() == manifest["mathlib"]
    assert f"version {manifest['lean']}" in run(["lake", "env", "lean", "--version"], fc)
    for name, expected in manifest["sources"].items():
        assert sha256((ROOT / name).read_bytes()).hexdigest() == expected, name
    for name, expected in manifest["ancestors"].items():
        assert sha256((src / name).read_bytes()).hexdigest() == expected, name
        assert (build / Path(name).with_suffix(".olean")).is_file(), name
    proofs = {}
    with tempfile.TemporaryDirectory(prefix="erdos1052-row47-") as folder:
        for module in MODULES:
            log = run(["lake", "env", "sh", "-c",
                       'export LEAN_PATH="$1:$4:$LEAN_PATH"; exec lean -j 1 '
                       '--root="$2" -o "$1/$3.olean" "$2/$3.lean"',
                       "sh", folder, str(ROOT), module, str(build)], fc)
            checked = inspect(log)
            assert checked and not proofs.keys() & checked.keys(), module
            proofs.update(checked)
    assert proofs == manifest["theorems"]
    assert all(set(axioms) <= AXIOMS for axioms in proofs.values())
    arithmetic = json.loads(run([sys.executable, str(ROOT / "replay-integer-path.py")]))
    assert arithmetic == manifest["arithmetic"]
    print(json.dumps({"theorems": proofs, "arithmetic": arithmetic}, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
