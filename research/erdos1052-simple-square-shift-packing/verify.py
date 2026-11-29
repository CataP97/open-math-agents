#!/usr/bin/env python3
"""Rebuild all Lean modules in a fresh directory and audit their theorem axioms."""

import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

R1 = "OMAReductions/R_Erdos1052_erdos_1052_R1"
R1_BLOB = "10c01c7ff558c9e08596993653aaa0a764ad4189"
MODULES = (
    "SquareShiftProducts",
    "SquareShiftPacking",
    "RecipientCardinality",
    R1,
    "ExactSquareSupport",
    "AbsoluteCardinality",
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
    passed = {}
    hashes = {}
    with TemporaryDirectory(prefix="erdos1052-square-shift-packing-") as temp:
        scratch = Path(temp)
        env = dict(os.environ)
        env["LEAN_PATH"] = os.pathsep.join(filter(None, [temp, env.get("LEAN_PATH")]))
        env["LEAN_NUM_THREADS"] = "1"
        for module in MODULES:
            file = root / f"{Path(module).name}.lean"
            raw = file.read_bytes()
            target = scratch / f"{module}.lean"
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(file, target)
            hashes[file.name] = hashlib.sha256(raw).hexdigest()
            flags = []
            if module == R1:
                blob = hashlib.sha1(f"blob {len(raw)}\0".encode() + raw).hexdigest()
                assert blob == R1_BLOB, blob
                # This pinned dependency predates the module docstring linter.
                flags = ["-Dlinter.style.moduleDocstring=false"]
            output = subprocess.run(
                ["lean", "-j1", *flags, f"--root={scratch}", "-o", f"{module}.olean", str(target)],
                cwd=scratch, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            )
            if output.returncode or re.search(r"(?:error|warning)(?:\([^)]*\))?:", output.stdout):
                raise RuntimeError(f"{module} failed\n{output.stdout}")
            required = set(re.findall(r"^#print axioms ([\w.]+)", raw.decode(), re.M))
            observed = {
                theorem: {item.strip() for item in (axioms or "").split(",") if item.strip()}
                for theorem, axioms in AXIOMS.findall(output.stdout)
            }
            assert (required or module == R1) and observed.keys() == required, (module, required, observed)
            assert all(axioms <= ALLOWED for axioms in observed.values()), observed
            assert not passed.keys() & observed.keys()
            passed.update({theorem: sorted(axioms) for theorem, axioms in observed.items()})
    print(json.dumps({
        "lean": lean_version,
        "formalConjecturesPin": FORMAL_CONJECTURES,
        "mathlibPin": MATHLIB,
        "productIdentityBlob": R1_BLOB,
        "modules": hashes,
        "audits": passed,
    }, indent=2))


if __name__ == "__main__":
    run_check()
