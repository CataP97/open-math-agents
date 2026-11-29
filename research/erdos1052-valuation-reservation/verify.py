#!/usr/bin/env python3
"""Check the source reservation theorems against the signed support basis."""

import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

SUPPORT_COMMIT = "7641104cb02102d440b07af4a742e85d4392aad6"
SUPPORT_HELPER = "924730f739d1a3273105531e16f45d22ce5fce7dc23f99bb38a66215b46d0561"
SUPPORT_MANIFEST = "2bb092279d3cf49dfb766236cd4c89954b3ed14d6de0a1602661e27a4883ac47"


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def load(name, path, digest):
    assert sha(path.read_bytes()) == digest, path
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def main():
    here = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root-reduction", type=Path, required=True)
    parser.add_argument("--window", type=Path, default=here.parent / "erdos1052-squarefree-window-residue")
    parser.add_argument("--support", type=Path, default=here.parent / "erdos1052-window-successor-support")
    args = parser.parse_args()
    sys.dont_write_bytecode = True
    support = load("support", args.support / "verify.py", SUPPORT_HELPER)
    window = load("window", args.window / "verify.py", support.HELPER_HASH)
    prior = (args.support / "verification.json").read_bytes()
    assert sha(prior) == SUPPORT_MANIFEST
    root = args.root_reduction.read_bytes()
    assert sha(root) == window.ROOT_SHA256
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    assert "version 4.33.1," in version
    for directory, pin in ((Path.cwd(), window.FORMAL_CONJECTURES),
                           (Path.cwd() / ".lake/packages/mathlib", window.MATHLIB)):
        actual = subprocess.check_output(["git", "-C", directory, "rev-parse", "HEAD"], text=True).strip()
        assert actual == pin, (directory, actual)
    manifest = {
        "lean": version, "formalConjecturesPin": window.FORMAL_CONJECTURES,
        "mathlibPin": window.MATHLIB, "registeredRootSHA256": window.ROOT_SHA256,
        "windowCommit": support.WINDOW_COMMIT, "supportCommit": SUPPORT_COMMIT,
        "supportManifestSHA256": SUPPORT_MANIFEST, "basisModules": {}, "modules": {}, "audits": {},
    }
    with TemporaryDirectory(prefix="erdos1052-reserved-") as temporary:
        work = Path(temporary)
        source = work / f"{window.ROOT_MODULE}.lean"
        source.parent.mkdir()
        source.write_bytes(root)
        env = dict(os.environ, LEAN_NUM_THREADS="1")
        env["LEAN_PATH"] = os.pathsep.join(filter(None, (temporary, env.get("LEAN_PATH"))))
        window.compile_module(window.ROOT_MODULE, work, env)
        bundles = (
            (args.window, support.WINDOW, "basisModules"),
            (args.support, {"ReservedSuccessors": json.loads(prior)["modules"]["ReservedSuccessors.lean"]},
             "basisModules"),
            (here, {"ValuationReservation": None}, "modules"),
        )
        for directory, pins, key in bundles:
            for module, pin in pins.items():
                name = f"{module}.lean"
                raw = (directory / name).read_bytes()
                actual = sha(raw)
                assert pin is None or actual == pin, name
                audits = support.compile_and_audit(window, module, raw, work, env)
                assert not manifest["audits"].keys() & audits.keys()
                manifest["audits"].update(audits)
                manifest[key][name] = actual
    print(json.dumps(manifest, indent=2))


if __name__ == "__main__":
    main()
