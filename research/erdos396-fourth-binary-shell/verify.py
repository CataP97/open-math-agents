#!/usr/bin/env python3
"""Recheck the two signed bases, rebuild the mask proofs, and replay the fourth shell."""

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

FORMAL_CONJECTURES = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
BASES = (
    ("e59e838cb5d61bf0d490b78202a2b71ff9d886b1",
     "f0b14b68d746c4dfbef426bdc842b99d1fdb41703c7cd35887ca2a405a964cd5",
     ("BinaryShell.lean", "LegendreObstruction.lean", "DigitSieve.lean")),
    ("e51031eb2c4c117859fbbad4b1b7934c00845b2d",
     "cd1f889f657d1151bab404419c440d031d6b3cacefd5e6ea2a1b7c6d2b895b2e",
     ("FastDigitSieve.lean", "MaskChecks.lean")),
)
MODULES = ("MaskSlack", "FourthWidth19", "WitnessListMasks", "WitnessListWidth20", "WitnessListWidth22")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REPORT = re.compile(
    r"^'([^']+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)", re.M | re.S
)


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def build(nodes, cached):
    included = {}
    audited = {}
    with TemporaryDirectory(prefix="erdos396-width-proof-") as temporary:
        work = Path(temporary)
        env = dict(os.environ, LEAN_NUM_THREADS="1")
        env["LEAN_PATH"] = os.pathsep.join(filter(None, (temporary, *cached, env.get("LEAN_PATH"))))
        for directory,name in nodes:
            raw = (directory/name).read_bytes()
            shutil.copyfile(directory/name, work/name)
            included[name] = digest(raw)
            compiled = subprocess.run(
                ["lean", "-j1", "--root="+temporary, "-o", str(Path(name).with_suffix(".olean")), name],
                cwd=work, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=False,
            )
            assert not compiled.returncode, (name, compiled.stdout)
            assert not re.search(r"(?:error|warning)(?:\([^)]*\))?:", compiled.stdout), compiled.stdout
            required = set(re.findall(r"^#print axioms ([\w.]+)", raw.decode(), re.M))
            observed = {
                lemma: sorted(part.strip() for part in (axioms or "").split(",") if part.strip())
                for lemma,axioms in REPORT.findall(compiled.stdout)
            }
            assert required and required == observed.keys(), (name, required, observed)
            assert all(set(axioms) <= ALLOWED for axioms in observed.values())
            audited.update(observed)
    return included, audited


def main():
    here = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--first-basis", type=Path, default=here.parent/"erdos396-binary-shell-bounds")
    parser.add_argument("--third-basis", type=Path, default=here.parent/"erdos396-third-binary-shell")
    parser.add_argument("--reuse-basis", type=Path, action="append", default=[])
    args = parser.parse_args()
    paths = (args.first_basis.resolve(), args.third_basis.resolve())
    cached = [str(directory.resolve()) for directory in args.reuse_basis]

    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    assert "version 4.33.1," in version, version
    for root, expected in ((Path.cwd(), FORMAL_CONJECTURES),
                           (Path.cwd()/".lake/packages/mathlib", MATHLIB)):
        actual = subprocess.check_output(["git", "-C", root, "rev-parse", "HEAD"], text=True).strip()
        assert actual == expected, (root, expected, actual)

    nodes = []
    pins = []
    for directory, (commit, manifest_hash, modules) in zip(paths, BASES, strict=True):
        raw = (directory/"verification.json").read_bytes()
        assert digest(raw) == manifest_hash, directory
        manifest = json.loads(raw)
        verified = {}
        for name in modules:
            expected = manifest["modules"][name]
            assert digest((directory/name).read_bytes()) == expected, name
            verified[name] = expected
            if not cached:
                nodes.append((directory,name))
        pins.append({"commit":commit, "manifest":manifest_hash, "modules":verified})
    nodes.extend((here,f"{name}.lean") for name in MODULES)
    with subprocess.Popen([sys.executable, here/"fourth_replay.py"],
                          text=True, stdout=subprocess.PIPE) as replay:
        modules, audits = build(nodes, cached)
        arithmetic_output, _ = replay.communicate()
        assert not replay.returncode, replay.returncode
        arithmetic = json.loads(arithmetic_output)
    result = {"lean":version, "formalConjecturesPin":FORMAL_CONJECTURES, "mathlibPin":MATHLIB,
              "basisPins":pins, "basisRebuilt":not cached, "modules":modules,
              "audits":audits, "arithmetic":arithmetic}
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
