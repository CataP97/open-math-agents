#!/usr/bin/env python3
"""Rebuild the repeated-prime budget and its successor consequence."""

import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

LATER_COMMIT = "1f4699ae882774f6e825e5da309440800808e681"
LATER_HELPER = "f043af2e6d282854beb445aa62cc010da6f43f7d76eee839b48988df7c7127b8"
LATER_MANIFEST = "b5a15a3b812c42d2f0846d28863274f988ed5b2a071ffa76fa5a38fc39aecf2a"


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def main():
    here = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root-reduction", type=Path, required=True)
    parser.add_argument("--window", type=Path, default=here.parent / "erdos1052-squarefree-window-residue")
    parser.add_argument("--successor", type=Path, default=here.parent / "erdos1052-window-successor-support")
    parser.add_argument("--modular", type=Path, default=here.parent / "erdos1052-odd-exponent-409")
    parser.add_argument("--later", type=Path, default=here.parent / "erdos1052-later-depth-exclusions")
    args = parser.parse_args()
    sys.dont_write_bytecode = True
    helper = args.later / "verify.py"
    assert sha(helper.read_bytes()) == LATER_HELPER
    spec = importlib.util.spec_from_file_location("later", helper)
    later = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(later)
    window = later.load(args.window / "verify.py", later.WINDOW_HELPER, "window")
    successor = later.load(args.successor / "verify.py", later.SUCCESSOR_HELPER, "successor")
    raw_manifest = (args.later / "verification.json").read_bytes()
    assert sha(raw_manifest) == LATER_MANIFEST
    prior = json.loads(raw_manifest)
    root = args.root_reduction.read_bytes()
    assert sha(root) == window.ROOT_SHA256
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    assert "version 4.33.1," in version
    for folder, expected in ((Path.cwd(), window.FORMAL_CONJECTURES),
                             (Path.cwd() / ".lake/packages/mathlib", window.MATHLIB)):
        actual = subprocess.check_output(["git", "-C", folder, "rev-parse", "HEAD"], text=True).strip()
        assert actual == expected, (folder, actual)
    arithmetic = subprocess.check_output([sys.executable, here / "replay.py"])
    assert arithmetic == (here / "replay.json").read_bytes()
    evidence = {
        "lean": version, "formalConjecturesPin": window.FORMAL_CONJECTURES, "mathlibPin": window.MATHLIB,
        "registeredRootSha256": window.ROOT_SHA256, "laterCommit": LATER_COMMIT,
        "laterManifestSHA256": LATER_MANIFEST, "laterVerifierSHA256": LATER_HELPER,
        "basisModules": {}, "modules": {}, "audits": {}, "arithmetic": json.loads(arithmetic),
    }
    bundles = (
        (args.window, successor.WINDOW, "basisModules"),
        (args.successor, {"ReservedSuccessors": later.SUCCESSOR_MODULE}, "basisModules"),
        (args.modular, {"Erdos1052PocklingtonPow": later.MODULAR_MODULE}, "basisModules"),
        (args.later, {Path(name).stem: pin for name, pin in prior["modules"].items()}, "basisModules"),
        (here, {"RepeatedBudget": None, "RepeatedSuccessors": None}, "modules"),
    )
    with TemporaryDirectory(prefix="erdos1052-repeat-budget-") as temporary:
        work = Path(temporary)
        layout = work / f"{window.ROOT_MODULE}.lean"
        layout.parent.mkdir()
        layout.write_bytes(root)
        env = dict(os.environ, LEAN_NUM_THREADS="1")
        env["LEAN_PATH"] = os.pathsep.join(filter(None, (temporary, env.get("LEAN_PATH"))))
        window.compile_module(window.ROOT_MODULE, work, env)
        for path, sources, key in bundles:
            for module, pin in sources.items():
                name = f"{module}.lean"
                raw = (path / name).read_bytes()
                actual = sha(raw)
                assert pin is None or actual == pin, (name, actual)
                audits = successor.compile_and_audit(window, module, raw, work, env)
                assert not evidence["audits"].keys() & audits.keys(), audits
                evidence["audits"].update(audits)
                evidence[key][name] = actual
    print(json.dumps(evidence, indent=2))


if __name__ == "__main__":
    main()
