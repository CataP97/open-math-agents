#!/usr/bin/env python3
"""Rebuild the registered unitary product lemma and the research modules."""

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
ROOT_SHA256 = "d32512613466869404a92c13482c3df7e30637e52f843218c38d5f8631c901d0"
ROOT_MODULE = "OMAReductions/R_Erdos1052_erdos_1052_R1"
MODULES = ("ProductIndices", "SquarefreeIndices", "BranchSupport", "SuccessorResidue")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REPORT = re.compile(r"^'([^']+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)",
                    re.M | re.S)


def compile_module(module, cwd, env):
    options = ["-Dlinter.style.moduleDocstring=false"] if module == ROOT_MODULE else []
    result = subprocess.run(
        ["lean", "-j1", *options, f"--root={cwd}", "-o", f"{module}.olean", f"{module}.lean"],
        cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, check=False,
    )
    assert result.returncode == 0, (module, result.stdout)
    assert not re.search(r"(?:error|warning)(?:\([^)]*\))?:", result.stdout), result.stdout
    return result.stdout


def main():
    source = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root-reduction", type=Path, required=True)
    args = parser.parse_args()
    root_reduction = args.root_reduction.read_bytes()
    assert hashlib.sha256(root_reduction).hexdigest() == ROOT_SHA256
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    assert "version 4.33.1," in version, version
    for root, wanted in ((Path.cwd(), FORMAL_CONJECTURES),
                         (Path.cwd() / ".lake/packages/mathlib", MATHLIB)):
        actual = subprocess.check_output(["git", "-C", root, "rev-parse", "HEAD"], text=True).strip()
        assert actual == wanted, (root, wanted, actual)
    arithmetic = json.loads(subprocess.check_output([sys.executable, source / "replay.py"], text=True))
    manifest = {
        "lean": version, "formalConjecturesPin": FORMAL_CONJECTURES, "mathlibPin": MATHLIB,
        "registeredRootSha256": ROOT_SHA256, "modules": {}, "audits": {}, "arithmetic": arithmetic,
    }

    with TemporaryDirectory(prefix="erdos1052-window-residue-") as temporary:
        work = Path(temporary)
        env = dict(os.environ, LEAN_NUM_THREADS="1")
        env["LEAN_PATH"] = os.pathsep.join(filter(None, (temporary, env.get("LEAN_PATH"))))
        layout = work / f"{ROOT_MODULE}.lean"
        layout.parent.mkdir()
        layout.write_bytes(root_reduction)
        compile_module(ROOT_MODULE, work, env)
        for module in MODULES:
            name = f"{module}.lean"
            raw = (source / name).read_bytes()
            (work / name).write_bytes(raw)
            manifest["modules"][name] = hashlib.sha256(raw).hexdigest()
            log = compile_module(module, work, env)
            required = set(re.findall(r"^#print axioms ([\w.]+)", raw.decode(), re.M))
            observed = {
                lemma: sorted(atom.strip() for atom in (axioms or "").split(",") if atom.strip())
                for lemma, axioms in REPORT.findall(log)
            }
            assert required and observed.keys() == required, (module, required, observed)
            assert all(set(axioms) <= ALLOWED for axioms in observed.values()), (module, observed)
            manifest["audits"].update(observed)
    print(json.dumps(manifest, indent=2))


if __name__ == "__main__":
    main()
