#!/usr/bin/env python3
"""Rebuild the signed chart dependency and the real curved-strip result."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

FORMAL_CONJECTURES = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
BASIS_COMMIT = "b60e5755ee144d0ba0af6f56b00e8cfdcf8a8249"
BASIS = {
    "ParabolicGeometry": "1d5cbb949c6361e2cbce011024dde4dcb8b6cb7de816cf59d8283ad4cf9f7942",
    "LineSpan": "4af2bd173d828f524994ab1813acdf8d4d951d29c1f8c80fb1ab27495a13144c",
    "LatticeCount": "9d1a7316c909405d3d8f872e31536371a459e13d08aca180a20c77c26e777b76",
    "EuclideanLines": "43106c7e86504190cee3fd88f4a0bdf0cabd687613ac97f200ab69639c1a8727",
}
MODULES = ("ConvexGap", "RealLineCharts", "RichGraph", "PairBudget", "StripCount")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REPORT = re.compile(r"^'([^']+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)",
                    re.M | re.S)


def main():
    here = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--basis", type=Path, default=here.parent / "erdos101-parabolic-strips")
    args = parser.parse_args()

    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    assert "version 4.33.1," in version, version
    for root, wanted in ((Path.cwd(), FORMAL_CONJECTURES),
                         (Path.cwd() / ".lake/packages/mathlib", MATHLIB)):
        found = subprocess.check_output(["git", "-C", root, "rev-parse", "HEAD"], text=True).strip()
        assert found == wanted, (root, wanted, found)
    arithmetic = json.loads(subprocess.check_output([sys.executable, here / "replay.py"], text=True))
    manifest = {
        "lean": version, "formalConjecturesPin": FORMAL_CONJECTURES, "mathlibPin": MATHLIB,
        "basisCommit": BASIS_COMMIT, "basisModules": {}, "modules": {}, "audits": {}, "arithmetic": arithmetic,
    }
    with TemporaryDirectory(prefix="erdos101-curved-strips-") as temporary:
        work = Path(temporary)
        env = dict(os.environ, LEAN_NUM_THREADS="1")
        env["LEAN_PATH"] = os.pathsep.join(filter(None, (temporary, env.get("LEAN_PATH"))))
        for module in (*BASIS, *MODULES):
            name = f"{module}.lean"
            in_basis = module in BASIS
            raw = ((args.basis if in_basis else here) / name).read_bytes()
            sha = hashlib.sha256(raw).hexdigest()
            if in_basis:
                assert sha == BASIS[module], (module, sha)
            manifest["basisModules" if in_basis else "modules"][name] = sha
            (work / name).write_bytes(raw)
            result = subprocess.run(
                ["lean", "-j1", f"--root={temporary}", "-o", f"{module}.olean", name],
                cwd=work, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            )
            assert result.returncode == 0, (module, result.stdout)
            assert not re.search(r"(?:error|warning)(?:\([^)]*\))?:", result.stdout), result.stdout
            required = set(re.findall(r"^#print axioms ([\w.]+)", raw.decode(), re.M))
            observed = {
                lemma: sorted(atom.strip() for atom in (axioms or "").split(",") if atom.strip())
                for lemma, axioms in REPORT.findall(result.stdout)
            }
            assert required and observed.keys() == required, (module, required, observed)
            assert all(set(axioms) <= ALLOWED for axioms in observed.values()), (module, observed)
            manifest["audits"].update(observed)
    print(json.dumps(manifest, indent=2))


if __name__ == "__main__":
    main()
