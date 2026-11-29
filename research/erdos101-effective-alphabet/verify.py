#!/usr/bin/env python3
"""Rebuild all Lean modules in a fresh directory and audit their theorem axioms."""

import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

MODULES = (
    "TensorBound",
    "EntropyToForm",
    "RectangleCount",
    "FourSymbols",
    "AffineAlphabet",
    "ParametrizedLines",
    "AffineRows",
    "JointEntropy",
    "StrictEntropy",
    "EntropyLaws",
    "NearAtom",
    "UniformGap",
    "PatternGap",
    "DependentTensor",
    "FixedTuples",
    "FiberBalance",
    "FiberTuples",
    "TuplePowerBound",
    "AlphabetEncoding",
    "FourSupports",
    "GeometricTransfer",
    "MixedValueGrowth",
    "HeavyRowGrowth",
    "LogAtom",
    "EffectiveEntropy",
    "EffectiveLines",
)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
FORMAL_CONJECTURES = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
AXIOMS = re.compile(r"^'([^']+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)",
                    re.M | re.S)


def run_check():
    root = Path(__file__).resolve().parent
    lean_version = subprocess.check_output(["lean", "--version"], text=True).strip()
    assert "version 4.33.1," in lean_version, lean_version
    fc = Path.cwd()
    for repo, revision in ((fc, FORMAL_CONJECTURES), (fc / ".lake/packages/mathlib", MATHLIB)):
        head = subprocess.check_output(["git", "-C", str(repo), "rev-parse", "HEAD"], text=True).strip()
        assert head == revision, (repo, head, revision)
    arithmetic = json.loads(subprocess.check_output(
        [sys.executable, str(root / "replay.py")], text=True))
    passed = {}
    hashes = {}
    with TemporaryDirectory(prefix="erdos101-effective-alphabet-") as temp:
        scratch = Path(temp)
        env = dict(os.environ)
        env["LEAN_PATH"] = os.pathsep.join(filter(None, [temp, env.get("LEAN_PATH")]))
        env["LEAN_NUM_THREADS"] = "1"
        for module in MODULES:
            file = root / f"{module}.lean"
            raw = file.read_bytes()
            shutil.copyfile(file, scratch / file.name)
            hashes[file.name] = hashlib.sha256(raw).hexdigest()
            output = subprocess.run(
                ["lean", "-j1", f"--root={scratch}", "-o", f"{module}.olean", file.name],
                cwd=scratch, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            )
            if output.returncode or re.search(r"(?:error|warning)(?:\([^)]*\))?:", output.stdout):
                raise RuntimeError(f"{module} failed\n{output.stdout}")
            required = set(re.findall(r"^#print axioms ([\w.]+)", raw.decode(), re.M))
            observed = {
                theorem: {item.strip() for item in (axioms or "").split(",") if item.strip()}
                for theorem, axioms in AXIOMS.findall(output.stdout)
            }
            assert required and observed.keys() == required, (module, required, observed)
            assert all(axioms <= ALLOWED for axioms in observed.values()), observed
            assert not passed.keys() & observed.keys()
            passed.update({theorem: sorted(axioms) for theorem, axioms in observed.items()})
    print(json.dumps({
        "lean": lean_version,
        "formalConjecturesPin": FORMAL_CONJECTURES,
        "mathlibPin": MATHLIB,
        "modules": hashes,
        "audits": passed,
        "arithmetic": arithmetic,
    }, indent=2))


if __name__ == "__main__":
    run_check()
