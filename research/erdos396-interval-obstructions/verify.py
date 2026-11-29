"""Rebuild the narrow formal proof and verify both integer interval covers."""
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
MODULES = ("LucasCheck", "WitnessCertificate", "IntervalObstruction", "CertifiedPrimes", "CertifiedWindows")
SCRIPTS = ("factor_tools.py", "scan.py", "check_scan.py", "build_primes.py", "build_windows.py")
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
    with tempfile.TemporaryDirectory(prefix="erdos396-window-replay-") as temp:
        work = Path(temp)
        for name in (*SCRIPTS, *(module + ".lean" for module in MODULES[:3])):
            shutil.copyfile(ROOT / name, work / name)
        run(sys.executable, str(work / "scan.py"), "--radius", "1024")
        (work / "scan.json").rename(work / "scan-radius1024.json")
        run(sys.executable, str(work / "build_primes.py"))
        run(sys.executable, str(work / "build_windows.py"))
        for name in ("scan-radius1024.json", "CertifiedPrimes.lean", "CertifiedWindows.lean"):
            assert (work / name).read_bytes() == (ROOT / name).read_bytes(), name
        for module in MODULES:
            audit += run(
                "lake", "env", "sh", "-c",
                'export LEAN_PATH="$1:$LEAN_PATH"; exec lean -j 1 -DwarningAsError=true '
                '--root="$1" -o "$1/$2.olean" "$1/$2.lean"',
                "verify", str(work), module, cwd=fc,
            )
    found = re.findall(r"'(Erdos396\w+\.\w+)' depends on axioms: \[([^\]]+)\]", audit)
    theorems = {name: sorted(a.strip() for a in values.split(",")) for name, values in found}
    assert sorted(theorems) == manifest["theorems"]
    assert all(set(axioms) <= ALLOWED for axioms in theorems.values())
    arithmetic = {}
    for key, name in (("narrow", "scan-radius1024.json"), ("wide", "scan-radius65536.json.gz")):
        arithmetic[key] = json.loads(run(sys.executable, str(ROOT / "check_scan.py"), str(ROOT / name)))
    arithmetic["monotonicity"] = json.loads(run(sys.executable, str(ROOT / "check_monotonicity.py")))
    assert arithmetic == manifest["arithmetic"]
    print(json.dumps({"theorems": theorems, "arithmetic": arithmetic}, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
