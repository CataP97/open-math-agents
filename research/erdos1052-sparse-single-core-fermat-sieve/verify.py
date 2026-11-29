#!/usr/bin/env python3
"""Build the Fermat sieve modules, audit the proofs, and replay the arithmetic."""

import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

FORMAL_CONJECTURES = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
MODULES = (
    "FermatProgression", "FermatTwenty", "FermatTwentyOne", "FermatTail",
    "SeedSplits", "SplitCertificates", "SeedPaths", "PathCertificates", "FermatClassification", "TwoBases",
)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REPORT = re.compile(r"^'([^']+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)",
                    re.M | re.S)


def main():
    source_dir = Path(__file__).resolve().parent
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    assert "version 4.33.1," in version, version
    for root, wanted in ((Path.cwd(), FORMAL_CONJECTURES),
                         (Path.cwd() / ".lake/packages/mathlib", MATHLIB)):
        found = subprocess.check_output(["git", "-C", root, "rev-parse", "HEAD"], text=True).strip()
        assert found == wanted, (root, wanted, found)
    arithmetic = json.loads(subprocess.check_output([sys.executable, source_dir / "replay.py"], text=True))
    manifest = {"lean": version, "formalConjecturesPin": FORMAL_CONJECTURES, "mathlibPin": MATHLIB,
                "modules": {}, "audits": {}, "arithmetic": arithmetic}
    with TemporaryDirectory(prefix="erdos1052-fermat-sieve-") as temporary:
        root = Path(temporary)
        env = dict(os.environ, LEAN_NUM_THREADS="1")
        env["LEAN_PATH"] = os.pathsep.join(filter(None, [temporary, env.get("LEAN_PATH")]))
        for module in MODULES:
            name = f"{module}.lean"
            raw = (source_dir / name).read_bytes()
            shutil.copyfile(source_dir / name, root / name)
            manifest["modules"][name] = hashlib.sha256(raw).hexdigest()
            compiled = subprocess.run(
                ["lean", "-j1", "--root=" + temporary, "-o", f"{module}.olean", name],
                cwd=root, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            )
            assert not compiled.returncode, (module, compiled.stdout)
            assert not re.search(r"(?:error|warning)(?:\([^)]*\))?:", compiled.stdout), compiled.stdout
            required = set(re.findall(r"^#print axioms ([\w.]+)", raw.decode(), re.M))
            observed = {
                name: sorted(atom.strip() for atom in (axioms or "").split(",") if atom.strip())
                for name, axioms in REPORT.findall(compiled.stdout)
            }
            assert required and observed.keys() == required, (module, required, observed)
            assert all(set(axioms) <= ALLOWED for axioms in observed.values())
            manifest["audits"].update(observed)
    print(json.dumps(manifest, indent=2))


if __name__ == "__main__":
    main()
