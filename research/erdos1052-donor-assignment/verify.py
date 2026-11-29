#!/usr/bin/env python3
"""Verify the pinned basis and rebuild the prime-power allocation proof."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

BASIS_COMMIT = "eb659dc7acebbb7921c48a81c96f706b875848e9"
BASIS_MANIFEST = "b2de0d9d79f91a8ac4d37a6623fb20f0f4f7788395ef6a63df405f970d8b143d"
FORMAL_CONJECTURES = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
BASIS_MODULES = ("PrimePowerOrder.lean", "JointOrder.lean")
MODULES = ("Allocation", "FeasibleSupply", "CeilingAssignment", "CapExample", "BalanceApplication")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REPORT = re.compile(r"^'([^']+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)",
                    re.M | re.S)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def main():
    here = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--basis-source", type=Path,
                        default=here.parent / "erdos1052-joint-prime-power-orders")
    parser.add_argument("--reuse-basis", type=Path, action="append", default=[],
                        help="Optional search path containing an already verified basis build")
    args = parser.parse_args()
    basis = args.basis_source.resolve()
    cached = [str(directory.resolve()) for directory in args.reuse_basis]
    raw = (basis / "verification.json").read_bytes()
    assert digest(raw) == BASIS_MANIFEST, basis
    previous = json.loads(raw)

    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    assert "version 4.33.1," in version, version
    for repo, expected in ((Path.cwd(), FORMAL_CONJECTURES),
                           (Path.cwd() / ".lake/packages/mathlib", MATHLIB)):
        actual = subprocess.check_output(["git", "-C", repo, "rev-parse", "HEAD"], text=True).strip()
        assert actual == expected, (repo, expected, actual)
    for name, expected in previous["modules"].items():
        assert digest((basis / name).read_bytes()) == expected, name

    arithmetic = json.loads(subprocess.check_output([sys.executable, here / "replay.py"], text=True))
    manifest = {"lean": version, "formalConjecturesPin": FORMAL_CONJECTURES, "mathlibPin": MATHLIB,
                "basisCommit": BASIS_COMMIT, "basisManifestSha256": BASIS_MANIFEST,
                "basisRebuilt": not cached, "modules": {}, "audits": {}, "arithmetic": arithmetic}
    with TemporaryDirectory(prefix="erdos1052-donor-assignment-") as temporary:
        work = Path(temporary)
        env = dict(os.environ, LEAN_NUM_THREADS="1")
        env["LEAN_PATH"] = os.pathsep.join(filter(None, [temporary, *cached, env.get("LEAN_PATH")]))
        base_nodes = [] if cached else [(basis, name) for name in BASIS_MODULES]
        new_nodes = [(here, f"{module}.lean") for module in MODULES]
        for directory, name in base_nodes + new_nodes:
            raw = (directory / name).read_bytes()
            shutil.copyfile(directory / name, work / name)
            manifest["modules"][name] = digest(raw)
            compiled = subprocess.run(
                ["lean", "-j1", "--root=" + temporary, "-o", str(Path(name).with_suffix(".olean")), name],
                cwd=work, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            )
            assert not compiled.returncode, (name, compiled.stdout)
            assert not re.search(r"(?:error|warning)(?:\([^)]*\))?:", compiled.stdout), compiled.stdout
            required = set(re.findall(r"^#print axioms ([\w.]+)", raw.decode(), re.M))
            observed = {
                theorem: sorted(atom.strip() for atom in (axioms or "").split(",") if atom.strip())
                for theorem, axioms in REPORT.findall(compiled.stdout)
            }
            assert required and observed.keys() == required, (name, required, observed)
            assert all(set(axioms) <= ALLOWED for axioms in observed.values())
            manifest["audits"].update(observed)
    print(json.dumps(manifest, indent=2))


if __name__ == "__main__":
    main()
