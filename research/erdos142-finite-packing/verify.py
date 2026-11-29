"""Recompile the finite packing theorems and rerun integer enumeration."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def run(*command, cwd=None):
    result = subprocess.run(command, cwd=cwd, capture_output=True, text=True)
    if result.returncode:
        sys.stderr.write(result.stdout + result.stderr)
        result.check_returncode()
    return result.stdout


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
    source = ROOT / "FiniteWithEndpoint.lean"
    with tempfile.TemporaryDirectory(prefix="erdos142-packing-") as folder:
        audit = run("lake", "env", "lean", "-j", "1", "-DwarningAsError=true",
                    f"--root={ROOT}", "-o", str(Path(folder) / "Packing.olean"), str(source), cwd=fc)
    found = re.findall(r"'(Erdos142FinitePacking\.\w+)' depends on axioms: \[([^\]]+)\]", audit)
    checked = {name: sorted(a.strip() for a in values.split(",")) for name, values in found}
    assert checked == manifest["theorems"]
    assert all(set(values) <= AXIOMS for values in checked.values())
    arithmetic = json.loads(run(sys.executable, str(ROOT / "replay.py")))
    assert arithmetic == manifest["arithmetic"]
    print(json.dumps({"theorems": checked, "arithmetic": arithmetic}, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
